#!/usr/bin/env python3
"""otcc_py full check for a Python-only sandbox (no gcc, no subprocess).

Same checks as check.sh, but
  * every Python program (otcc_py.py, the generated programs, tests/*.py)
    runs IN-PROCESS: own argv / stdin / stdout / stderr / cwd / env, fresh
    module state per run;
  * every gcc result (compiler output of the reference binary) comes from
    golden.json, recorded on a machine with gcc by:
        python3 sandbox/check_sandbox.py --record
    A gcc command or binary run that is not in golden.json fails the check.

Usage (from the repository root, or via the bundle):
    import check_sandbox; check_sandbox.main()          # all sections
    check_sandbox.main(["4", "9:7-9"])                 # some sections / images of 9
    check_sandbox.main(budget=6)                        # resumable: ~6 s per call,
                                                        # the next call continues
Sections 1..12 follow check.sh (10 = gcc UBSan, replayed as recorded);
section 9 is split per image, codec and phase (9:1.1.e .. 9:9.3.d).
Sandbox limits it is built for: <=100 files in the working directory (test
images live in memory / one zip, no __pycache__, scratch removed after each
unit) and a wall-clock limit per call (budget + state file).
"""
import base64
import hashlib
import io
import json
import os
import sys
import tempfile
import time
import traceback
import types
import zlib

sys.dont_write_bytecode = True     # no __pycache__ files (sandbox file limit)

try:                       # only used by --record (machine with gcc)
    import subprocess as _real_subprocess
except Exception:          # pragma: no cover - sandbox may forbid it
    _real_subprocess = None

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)                       # repository root
GOLDEN_PATH = os.path.join(HERE, "golden.json")
PY = sys.executable or "python3"
MODE = "replay"                                    # or "record"
ROOT_B = os.fsencode(ROOT)


# ---------------------------------------------------------------- helpers

def sha(b):
    return hashlib.sha256(b).hexdigest()


def rel(p):
    """path with the repository root replaced: goldens are machine independent"""
    return p.replace(ROOT, "<ROOT>") if isinstance(p, str) else p


class GoldenBytes:
    """large gcc output kept only as a hash: compares equal to the right bytes"""
    def __init__(self, h, n):
        self.sha, self.n = h, n

    def __eq__(self, other):
        if isinstance(other, GoldenBytes):
            return self.sha == other.sha
        if isinstance(other, (bytes, bytearray)):
            return len(other) == self.n and sha(bytes(other)) == self.sha
        return NotImplemented

    def __len__(self):
        return self.n

    def __repr__(self):
        return f"<gcc output {self.n} bytes sha256={self.sha[:12]}>"


class CompletedProcess:
    def __init__(self, args, returncode, stdout=None, stderr=None):
        self.args, self.returncode, self.stdout, self.stderr = args, returncode, stdout, stderr

    def check_returncode(self):
        if self.returncode:
            raise CalledProcessError(self.returncode, self.args, self.stdout, self.stderr)


class CalledProcessError(Exception):
    def __init__(self, returncode, cmd, output=None, stderr=None):
        super().__init__(returncode, cmd)
        self.returncode, self.cmd, self.output, self.stdout, self.stderr = returncode, cmd, output, output, stderr

    def __str__(self):
        err = self.stderr
        if isinstance(err, bytes):
            err = err.decode("utf-8", "replace")
        return f"Command {self.cmd!r} returned non-zero exit status {self.returncode}." + \
               (f"\n{err.strip()[-2000:]}" if err else "")


# ---------------------------------------------------------- golden store

_golden = {}
_bins = {}          # absolute binary path -> gcc key


def _enc(b):
    return base64.b64encode(zlib.compress(b, 9)).decode()


def _dec(s):
    return zlib.decompress(base64.b64decode(s))


def _gcc_key(cmd, cwd):
    args = cmd[1:]
    out, flags, srcs = None, [], []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "-o":
            out = args[i + 1]
            i += 2
            continue
        if a.endswith(".c"):
            srcs.append(a)
        else:
            flags.append(a)
        i += 1
    if out is None:
        raise RuntimeError(f"gcc without -o: {cmd}")
    src_h, hdr_h, dirs = [], {}, set()
    for s in srcs:
        p = s if os.path.isabs(s) else os.path.join(cwd, s)
        with open(p, "rb") as f:
            src_h.append(sha(f.read()))
        dirs.add(os.path.dirname(os.path.abspath(p)))
    for d in sorted(dirs):
        for n in sorted(os.listdir(d)):
            if n.endswith(".h"):
                with open(os.path.join(d, n), "rb") as f:
                    hdr_h[n] = sha(f.read())
    key = sha(json.dumps([flags, src_h, hdr_h]).encode())
    outp = out if os.path.isabs(out) else os.path.join(cwd, out)
    return key, os.path.abspath(outp)


def _norm_out(b):
    return b.replace(ROOT_B, b"<ROOT>")


def _denorm_out(b):
    return b.replace(b"<ROOT>", ROOT_B)


def _run_gcc(cmd, cwd):
    key, outp = _gcc_key(cmd, cwd)
    gk = "gcc:" + key
    if MODE == "record":
        r = _real_subprocess.run(cmd, cwd=cwd, capture_output=True)
        _golden[gk] = r.returncode
        if r.returncode:
            sys.stderr.write(r.stderr.decode("utf-8", "replace"))
    elif gk not in _golden:
        raise RuntimeError(f"no golden for {' '.join(map(rel, cmd))} - re-record golden.json")
    _bins[outp] = key
    return _golden[gk], b"", b""


def _run_bin(cmd, stdin, cwd, env, hash_only):
    path = os.path.abspath(cmd[0] if os.path.isabs(cmd[0]) else os.path.join(cwd, cmd[0]))
    gkey = _bins[path]
    in_h = stdin.sha if isinstance(stdin, GoldenBytes) else sha(stdin)
    key = "bin:" + sha(json.dumps([gkey, [rel(a) for a in cmd[1:]], in_h]).encode())
    if MODE == "record":
        r = _real_subprocess.run([path] + cmd[1:], input=stdin, cwd=cwd, env=env, capture_output=True)
        rec = {"rc": r.returncode, "err": _enc(_norm_out(r.stderr))}
        if hash_only:
            rec["sha"], rec["n"] = sha(r.stdout), len(r.stdout)
        else:
            rec["out"] = _enc(_norm_out(r.stdout))
        _golden[key] = rec
        return r.returncode, r.stdout, r.stderr      # real bytes: chains keep working
    if key not in _golden:
        raise RuntimeError(f"no golden for run of {rel(path)} {cmd[1:]} - re-record golden.json")
    rec = _golden[key]
    out = GoldenBytes(rec["sha"], rec["n"]) if "sha" in rec else _denorm_out(_dec(rec["out"]))
    return rec["rc"], out, _denorm_out(_dec(rec["err"]))


# ------------------------------------------------ in-process python runner

_code_cache = {}


def _run_python(script, args, stdin, cwd, env):
    path = script if os.path.isabs(script) else os.path.join(cwd, script)
    path = os.path.abspath(path)
    with open(path, "rb") as f:
        src = f.read()
    ck = (path, sha(src))
    code = _code_cache.get(ck)
    if code is None:
        code = compile(src, path, "exec")
        _code_cache[ck] = code
    saved = (sys.argv, sys.stdin, sys.stdout, sys.stderr, os.getcwd(), dict(os.environ),
             list(sys.path), set(sys.modules), sys.getrecursionlimit(), sys.modules.get("subprocess"))
    out_b, err_b = io.BytesIO(), io.BytesIO()
    w_in = io.TextIOWrapper(io.BytesIO(stdin), encoding="utf-8")
    w_out = io.TextIOWrapper(out_b, encoding="utf-8", write_through=True)
    w_err = io.TextIOWrapper(err_b, encoding="utf-8", write_through=True)
    rc = 0
    try:
        sys.argv = [path] + list(args)
        sys.stdin, sys.stdout, sys.stderr = w_in, w_out, w_err
        os.chdir(cwd)
        if env is not None:
            os.environ.clear()
            os.environ.update(env)
        sys.path.insert(0, os.path.dirname(path))
        sys.modules["subprocess"] = SHIM           # tests/*.py launching more programs
        g = {"__name__": "__main__", "__file__": path, "__builtins__": __builtins__}
        try:
            exec(code, g)
        except SystemExit as e:
            c = e.code
            if c is None:
                rc = 0
            elif isinstance(c, int):
                rc = c
            else:
                w_err.write(str(c) + "\n")
                rc = 1
        except BaseException:
            w_err.write(traceback.format_exc())
            rc = 1
        try:
            w_out.flush()
            w_err.flush()
        except Exception:
            pass
    finally:
        (sys.argv, sys.stdin, sys.stdout, sys.stderr, cwd0, env0, path0, mods0, lim, sp) = saved
        os.chdir(cwd0)
        os.environ.clear()
        os.environ.update(env0)
        sys.path[:] = path0
        sys.setrecursionlimit(lim)
        for m in list(sys.modules):                 # fresh state next run (otcc_rt, modules)
            if m not in mods0:
                f = getattr(sys.modules[m], "__file__", None) or ""
                if not f or os.path.abspath(f).startswith(ROOT):
                    del sys.modules[m]
        if sp is None:
            sys.modules.pop("subprocess", None)
        else:
            sys.modules["subprocess"] = sp
        for w in (w_in, w_out, w_err):
            try:
                w.detach()
            except Exception:
                pass
    return rc, out_b.getvalue(), err_b.getvalue()


# ------------------------------------------------- subprocess replacement

def run(cmd, input=None, capture_output=False, check=False, text=False, cwd=None, env=None,
        stdout=None, stderr=None, _hash_only=False, **kw):
    cmd = [os.fspath(c) for c in cmd]
    cwd = os.path.abspath(cwd or os.getcwd())
    stdin = input if input is not None else b""
    if isinstance(stdin, bytearray):
        stdin = bytes(stdin)
    if isinstance(stdin, str):
        stdin = stdin.encode("utf-8")
    exe = os.path.basename(cmd[0])
    if cmd[0] == PY or exe.startswith("python"):
        rc, out, err = _run_python(cmd[1], cmd[2:], stdin, cwd, env)
    elif exe == "gcc":
        rc, out, err = _run_gcc(cmd, cwd)
    elif os.path.abspath(cmd[0] if os.path.isabs(cmd[0]) else os.path.join(cwd, cmd[0])) in _bins:
        rc, out, err = _run_bin(cmd, stdin, cwd, env, _hash_only)
    else:
        raise RuntimeError(f"cannot run {cmd[0]!r} in the sandbox")
    if text:
        if isinstance(out, (bytes, bytearray)):
            out = bytes(out).decode("utf-8", "replace")
        err = err.decode("utf-8", "replace")
    if not capture_output and stdout is None:
        if out:
            print(out if isinstance(out, str) else bytes(out).decode("utf-8", "replace"), end="")
        out = None
    if not capture_output and stderr is None:
        if err:
            print(err if isinstance(err, str) else err.decode("utf-8", "replace"), end="")
        err = None
    r = CompletedProcess(cmd, rc, out, err)
    if check:
        r.check_returncode()
    return r


SHIM = types.ModuleType("subprocess")
SHIM.run = run
SHIM.CompletedProcess = CompletedProcess
SHIM.CalledProcessError = CalledProcessError
SHIM.PIPE, SHIM.STDOUT, SHIM.DEVNULL = -1, -2, -3


class _Names:
    """deterministic tempfile names: identical paths in record and replay"""
    def __init__(self):
        self.i = 0

    def __iter__(self):
        return self

    def __next__(self):
        self.i += 1
        return "t%04d" % self.i


# --------------------------------------------------------------- checks

T = os.path.join(ROOT, "_sbx")           # scratch (inside the working directory)
IMG = os.path.join(ROOT, "_sbx_img")    # virtual: images are kept in memory
IMG_ZIP = os.path.join(ROOT, "_sbx_imgs.zip")
STATE = os.path.join(ROOT, "_sbx_state.json")
IMGS = {}                                  # path under IMG -> bytes


def rd(p):
    if p in IMGS:
        return IMGS[p]
    with open(p, "rb") as f:
        return f.read()


def wr(p, b):
    with open(p, "wb") as f:
        f.write(b)


def py(script, *args, stdin=b"", cwd=ROOT, env=None, quiet_err=False):
    r = run([PY, script] + list(args), input=stdin, capture_output=True, cwd=cwd, env=env)
    if r.returncode != 0:
        raise AssertionError(f"python {os.path.basename(script)} {' '.join(args)}: rc={r.returncode}\n"
                             + r.stderr.decode("utf-8", "replace")[-3000:])
    if not quiet_err and r.stderr:
        raise AssertionError(f"python {os.path.basename(script)}: unexpected stderr (leak/trap?):\n"
                             + r.stderr.decode("utf-8", "replace")[-3000:])
    return r.stdout


def gcc(*args, cwd=ROOT):
    run(["gcc"] + list(args), check=True, cwd=cwd)


def binrun(path, *args, stdin=b"", hash_only=True, cwd=ROOT):
    r = run([path] + list(args), input=stdin, capture_output=True, cwd=cwd, _hash_only=hash_only)
    if r.returncode != 0:
        raise AssertionError(f"gcc binary {os.path.basename(path)} rc={r.returncode}: "
                             + r.stderr.decode("utf-8", "replace")[-2000:])
    return r.stdout


def same(a, b, what):
    if not (a == b if isinstance(a, GoldenBytes) else b == a):
        la, lb = len(a), len(b)
        raise AssertionError(f"{what}: differ ({la} vs {lb} bytes)")


NOLSAN = None


def nolsan():
    e = dict(os.environ)
    e["OTCC_LSAN"] = "0"
    return e


SYNTH5 = ["grad_1x1.ppm", "grad_64x64.ppm", "noise_65x63.ppm", "noise_97x101.ppm", "white_65x129.ppm"]
REAL4 = ["photo128.ppm", "screen128.ppm", "photo256.ppm", "clic_caroline_1000x333.ppm"]


def all_imgs():
    return sorted(IMGS)


def nine():
    return [os.path.join(IMG, n) for n in SYNTH5] + [os.path.join(ROOT, "tests", "data", n) for n in REAL4]


def s1():
    """self-hosting fixpoint"""
    src = rd(os.path.join(ROOT, "otcc_py.c"))
    ref = rd(os.path.join(ROOT, "otcc_py.py"))
    gcc("-O2", "-Wall", "-Wextra", "otcc_py.c", "-o", os.path.join(T, "stage0"))
    same(binrun(os.path.join(T, "stage0"), stdin=src), ref, "gcc stage0 output vs otcc_py.py")
    s1py = py("otcc_py.py", stdin=src)
    wr(os.path.join(T, "s1.py"), s1py)
    s2py = py(os.path.join(T, "s1.py"), stdin=src)
    same(s1py, s2py, "s1.py vs s2.py")
    same(s1py, ref, "s1.py vs otcc_py.py")
    return "stage0(gcc, golden) == s1.py == s2.py == otcc_py.py"


def s2():
    """tests: output of the Python build == gcc build"""
    done = []
    for t in ("test_semantics", "test_types", "test_pp_intrinsics"):
        b = os.path.join(T, t)
        gcc("-O2", "-fno-strict-aliasing", "-w", f"tests/{t}.c", "-o", b)
        g = binrun(b, hash_only=False)
        p = py("otcc_py.py", stdin=rd(f"{ROOT}/tests/{t}.c"))
        wr(os.path.join(T, t + ".py"), p)
        o = py(os.path.join(T, t + ".py"), env=nolsan())
        o = b"".join(l for l in o.splitlines(True) if not l.startswith(b"dialect="))
        same(g, o, t)
        done.append(t)
    return ", ".join(done) + " == gcc"


def test_script(name):
    r = run([PY, os.path.join("tests", name)], capture_output=True, cwd=ROOT)
    txt = (r.stdout.decode("utf-8", "replace") + r.stderr.decode("utf-8", "replace")).strip()
    if r.returncode != 0:
        raise AssertionError(f"tests/{name} rc={r.returncode}\n{txt[-3000:]}")
    return txt.splitlines()[-1] if txt else "ok"


def s3():
    """ASan/LSan"""
    return test_script("test_asan.py")


def s4():
    """palic89: Python stream == gcc stream, round-trip"""
    gcc("-std=c89", "-pedantic", "-Wall", "-Wextra", "-O2", "examples/palic89/palic89_typed.c",
        "-o", os.path.join(T, "palic89"))
    p = py("otcc_py.py", stdin=rd(f"{ROOT}/examples/palic89/palic89_typed.c"))
    same(p, rd(f"{ROOT}/examples/palic89/palic89_typed.py"), "generated palic89_typed.py vs repo copy")
    pp = os.path.join(T, "palic89.py")
    wr(pp, p)
    n = 0
    for f in all_imgs():
        img = rd(f)
        g = binrun(os.path.join(T, "palic89"), stdin=img)
        s = py(pp, stdin=img, env=nolsan())
        same(g, s, f"stream {os.path.basename(f)}")
        d = py(pp, stdin=s, env=nolsan())
        same(img, d, f"decode {os.path.basename(f)}")
        n += 1
    return f"{n} images: streams identical to gcc, decoded == original"


def s5():
    """modular build (otcc_rt + extern globals + cross-module ASan)"""
    return test_script("test_modules.py")


def _pyr53_build(d, trap):
    os.makedirs(d, exist_ok=True)
    ex = os.path.join(ROOT, "examples", "pyr53")
    for n in os.listdir(ex):
        if n.endswith((".c", ".h")):
            wr(os.path.join(d, n), rd(os.path.join(ex, n)))
    O = os.path.join(ROOT, "otcc_py.py")
    t = ["--trap"] if trap else []
    wr(os.path.join(d, "otcc_rt.py"), py(O, "--emit-rt", cwd=d))
    wr(os.path.join(d, "fse4_mini.py"), py(O, *t, "--mod", "fse4_mini", stdin=rd(os.path.join(d, "fse4_mini.c")), cwd=d))
    wr(os.path.join(d, "xf16_scalar.py"), py(O, *t, "--mod", "xf16_scalar", stdin=rd(os.path.join(d, "xf16_scalar.c")), cwd=d))
    extra = ["--src", "pyr53_scalar.c"] if trap else []
    wr(os.path.join(d, "pyr53_scalar.py"), py(O, *t, "--use-rt", *extra, stdin=rd(os.path.join(d, "pyr53_scalar.c")), cwd=d))
    return os.path.join(d, "pyr53_scalar.py")


def s6():
    """pyr53 modular example (round-trip + partial decode -a 12/-a 14 vs gcc)"""
    P = os.path.join(T, "pyr53")
    script = _pyr53_build(P, False)
    gb = os.path.join(P, "pyr53_gcc")
    gcc("-O2", "-Wall", "-Wextra", "fse4_mini.c", "xf16_scalar.c", "pyr53_scalar.c", "-o", gb, cwd=P)
    n = 0
    for name in SYNTH5:
        img = rd(os.path.join(IMG, name))
        g = binrun(gb, stdin=img, cwd=P)
        s = py(script, stdin=img, cwd=P)
        same(g, s, f"pyr53 stream {name}")
        d = py(script, stdin=s, cwd=P)          # == gcc stream, checked above
        same(binrun(gb, stdin=s, cwd=P), d, f"pyr53 decode {name}")
        n += 1
    big_img = rd(os.path.join(IMG, "noise_97x101.ppm"))
    big = py(script, stdin=big_img, cwd=P)
    same(binrun(gb, stdin=big_img, cwd=P), big, "pyr53 big stream")
    for a in ("12", "14"):
        same(binrun(gb, "-a", a, stdin=big, cwd=P), py(script, "-a", a, stdin=big, cwd=P), f"partial decode -a {a}")
    return f"{n} images + partial decode -a 12/-a 14 identical to gcc, 0 leaks"


def s7():
    """diagnostics & dialect rules"""
    return " | ".join(test_script(n) for n in ("test_diag.py", "test_link_static.py", "test_argv_utf8.py", "test_linebuf.py"))


def s8():
    """palic89_codec.c (codec-Argon, unmodified) vs gcc"""
    gb = os.path.join(T, "palic89_codec")
    gcc("-O2", "-w", "examples/palic89/palic89_codec.c", "-o", gb)
    pp = os.path.join(T, "palic89_codec.py")
    wr(pp, py("otcc_py.py", "--src", "palic89_codec.c", stdin=rd(f"{ROOT}/examples/palic89/palic89_codec.c")))
    n = 0
    for f in all_imgs():
        img = rd(f)
        s = py(pp, "c", stdin=img)
        same(binrun(gb, "c", stdin=img), s, f"codec stream {os.path.basename(f)}")
        same(img, py(pp, "d", stdin=s), f"codec decode {os.path.basename(f)}")
        n += 1
    return f"{n} images identical to gcc, 0 leaks"


CODECS9 = ["palic89_typed", "palic89_codec", "pyr53"]
CACHE = os.path.join(ROOT, "_sbx_cache.zip")   # trap builds + streams between units
_cache = None


def _cache_load():
    global _cache
    if _cache is None:
        import zipfile
        _cache = {}
        if os.path.exists(CACHE):
            with zipfile.ZipFile(CACHE) as z:
                for n in z.namelist():
                    _cache[n] = z.read(n)
    return _cache


def _cache_save():
    import zipfile
    with zipfile.ZipFile(CACHE + ".new", "w", zipfile.ZIP_STORED) as z:   # fast: no compression
        for n, b in sorted(_cache.items()):
            z.writestr(n, b)
    os.replace(CACHE + ".new", CACHE)


def cache_get(n):
    return _cache_load().get(n)


def cache_put(n, b):
    _cache_load()[n] = bytes(b)
    _cache_save()


def cache_del(n):
    if _cache_load().pop(n, None) is not None:
        _cache_save()


def _trap_codec(c):
    """--trap build of codec c (1..3), cached; returns script, cwd, enc/dec args, env"""
    O = os.path.join(ROOT, "otcc_py.py")
    pre = f"trap{c}/"
    names = {1: ["p89t_trap.py"], 2: ["p89c_trap.py"],
             3: ["otcc_rt.py", "fse4_mini.py", "xf16_scalar.py", "pyr53_scalar.py"]}[c]
    if any(cache_get(pre + n) is None for n in names):
        if c == 1:
            built = {names[0]: py(O, "--trap", "--src", "palic89_typed.c",
                                  stdin=rd(f"{ROOT}/examples/palic89/palic89_typed.c"))}
        elif c == 2:
            built = {names[0]: py(O, "--trap", "--src", "palic89_codec.c",
                                  stdin=rd(f"{ROOT}/examples/palic89/palic89_codec.c"))}
        else:
            bd = os.path.join(T, "pyr53_build")
            _pyr53_build(bd, True)
            built = {n: rd(os.path.join(bd, n)) for n in names}
        for n, b in built.items():
            _cache_load()[pre + n] = b
        _cache_save()
    d = os.path.join(T, f"trap{c}")
    os.makedirs(d, exist_ok=True)
    for n in names:
        wr(os.path.join(d, n), cache_get(pre + n))
    script = os.path.join(d, names[-1])
    if c == 1:
        return script, d, [], [], nolsan()
    if c == 2:
        return script, d, ["c"], ["d"], None
    return script, d, [], [], None


def s9_unit(k, c, phase):
    """one image x one codec of section 9; phase 'e' encodes (stream kept in the
    cache), 'd' decodes and compares with the original"""
    f = nine()[k - 1]
    img = rd(f)
    b = os.path.basename(f)
    script, cwd, ea, da, env = _trap_codec(c)
    key = f"stream/{k}.{c}"
    if phase == "e":
        st = py(script, *ea, stdin=img, cwd=cwd, env=env)
        cache_put(key, st)
        return f"{CODECS9[c - 1]} {b}: encoded {len(st)} bytes, 0 traps"
    st = cache_get(key)
    if st is None:                       # decode unit run alone
        st = py(script, *ea, stdin=img, cwd=cwd, env=env)
    same(img, py(script, *da, stdin=st, cwd=cwd, env=env), f"trap {CODECS9[c - 1]} {b}")
    cache_del(key)
    return f"{CODECS9[c - 1]} {b}: decoded == original, 0 traps, 0 leaks"


def s9():
    """--trap on three codecs (5 synthetic + 4 real crops incl. CLIC 1000x333)"""
    for k in range(1, len(nine()) + 1):
        for c in (1, 2, 3):
            s9_unit(k, c, "e")
            s9_unit(k, c, "d")
    return f"palic89_typed, palic89_codec, modular pyr53 ({len(nine())} images each): 0 traps, 0 leaks"


def s10():
    """gcc UBSan cross-check (recorded gcc runs, replayed)"""
    ub = ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    b1, b2, b3 = (os.path.join(T, n) for n in ("p89t_ub", "p89c_ub", "p53_ub"))
    gcc(*ub, "examples/palic89/palic89_typed.c", "-o", b1)
    gcc(*ub, "-w", "examples/palic89/palic89_codec.c", "-o", b2)
    gcc(*ub, "examples/pyr53/fse4_mini.c", "examples/pyr53/xf16_scalar.c", "examples/pyr53/pyr53_scalar.c", "-o", b3)
    n = 0
    for f in nine():
        img = rd(f)
        b = os.path.basename(f)
        same(img, binrun(b1, stdin=binrun(b1, stdin=img)), f"UBSan palic89_typed {b}")
        same(img, binrun(b2, "d", stdin=binrun(b2, "c", stdin=img)), f"UBSan palic89_codec {b}")
        same(img, binrun(b3, stdin=binrun(b3, stdin=img)), f"UBSan pyr53 {b}")
        n += 1
    return f"palic89_typed, palic89_codec, pyr53 ({n} images each): 0 UB (as recorded with gcc)"


def s11():
    """--pedantic scan on otcc_py.c and three codecs"""
    O = os.path.join(ROOT, "otcc_py.py")
    ex = os.path.join(ROOT, "examples")
    pw = ["--pedantic", "--Werror"]
    py(O, *pw, "--src", "otcc_py.c", stdin=rd(os.path.join(ROOT, "otcc_py.c")))
    py(O, *pw, "--src", "palic89_typed.c", stdin=rd(f"{ex}/palic89/palic89_typed.c"))
    py(O, *pw, "--src", "palic89_codec.c", stdin=rd(f"{ex}/palic89/palic89_codec.c"))
    py(O, *pw, "--mod", "fse4_mini", "-I", "examples/pyr53", stdin=rd(f"{ex}/pyr53/fse4_mini.c"))
    py(O, *pw, "--mod", "xf16_scalar", "-I", "examples/pyr53", stdin=rd(f"{ex}/pyr53/xf16_scalar.c"))
    py(O, *pw, "--use-rt", "-I", "examples/pyr53", "--src", "pyr53_scalar.c", stdin=rd(f"{ex}/pyr53/pyr53_scalar.c"))
    return "otcc_py.c, palic89_typed, palic89_codec, pyr53: 0 warnings"


def s12():
    """expression precedence fuzzer & v8.5 codegen checks"""
    return test_script("test_expr_fuzz.py") + " | " + test_script("test_v85_codegen.py")


SECTIONS = [("1", s1), ("2", s2), ("3", s3), ("4", s4), ("5", s5), ("6", s6), ("7", s7),
            ("8", s8), ("9", s9), ("10", s10), ("11", s11), ("12", s12)]


def _load_imgs():
    """test images (make_tests.py) in memory; one zip on disk between calls"""
    import shutil
    import zipfile
    if not os.path.exists(IMG_ZIP):
        tmp = os.path.join(T, "img_gen")
        py(os.path.join(ROOT, "examples", "palic89", "make_tests.py"), tmp, quiet_err=True)
        with zipfile.ZipFile(IMG_ZIP, "w", zipfile.ZIP_DEFLATED) as z:
            for n in sorted(os.listdir(tmp)):
                if n.endswith(".ppm"):
                    z.write(os.path.join(tmp, n), n)
        shutil.rmtree(tmp)
    IMGS.clear()
    with zipfile.ZipFile(IMG_ZIP) as z:
        for n in z.namelist():
            IMGS[os.path.join(IMG, n)] = z.read(n)


def _clean():
    """remove scratch files after each unit (sandbox file limit)"""
    import shutil
    for d in (T, os.path.join(ROOT, "_sbx_tmp")):
        shutil.rmtree(d, ignore_errors=True)
    os.makedirs(T, exist_ok=True)
    os.makedirs(os.path.join(ROOT, "_sbx_tmp"), exist_ok=True)


def _prepare():
    _clean()
    tempfile.tempdir = os.path.join(ROOT, "_sbx_tmp")
    tempfile._name_sequence = _Names()
    _load_imgs()


U9 = [f"9:{k}.{c}.{ph}" for k in range(1, 10) for c in (1, 2, 3) for ph in "ed"]


def _units(which):
    """'4' -> section 4; '9' -> all of 9; '9:3' / '9:7-9' -> those images of 9;
    '9:9.3' -> image 9 x codec 3; '9:9.3.e' -> just its encode step.
    A unit of 9 is one image x one codec x one phase: 9:<image>.<codec>.<e|d>"""
    all_u = []
    for num, _ in SECTIONS:
        all_u += U9 if num == "9" else [num]
    if not which:
        return all_u
    out = set()
    for w in which:
        w = str(w)
        if w == "9":
            out |= set(U9)
        elif w.startswith("9:"):
            spec = w[2:]
            if "." in spec:
                out |= {u for u in U9 if u == w or u.startswith(w + ".")}
            else:
                lo, hi = spec.split("-") if "-" in spec else (spec, spec)
                ks = range(int(lo), int(hi) + 1)
                out |= {u for u in U9 if int(u[2:].split(".")[0]) in ks}
        else:
            out.add(w)
    unknown = out - set(all_u)
    if unknown:
        raise SystemExit(f"unknown section/unit: {sorted(unknown)}")
    return [u for u in all_u if u in out]


def _run_unit(u):
    if u.startswith("9:"):
        k, c, ph = u[2:].split(".")
        return s9_unit(int(k), int(c), ph)
    return dict(SECTIONS)[u]()


def _title(u):
    if u.startswith("9:"):
        k, c, ph = u[2:].split(".")
        return f"--trap {CODECS9[int(c) - 1]}, image {k}/9, {'encode' if ph == 'e' else 'decode'}"
    return dict(SECTIONS)[u].__doc__


def _save_state(state):
    with open(STATE + ".new", "w") as f:
        json.dump(state, f)
    os.replace(STATE + ".new", STATE)


def main(which=None, record=False, budget=None, reset=False, t_start=None, times=False):
    """budget (seconds, counted from t_start): a unit is not started when its
    expected time (recorded here x measured sandbox speed) would not fit; at
    least one unit runs per call. Progress is kept in _sbx_state.json; the next
    call with the same selection continues. A unit that killed the previous
    call (container time limit) is reported as TIMEOUT instead of retried."""
    global MODE, _cache
    MODE = "record" if record else "replay"
    t_start = t_start or time.time()
    _golden.clear()
    if not record:
        with open(GOLDEN_PATH, "r") as f:
            _golden.update(json.load(f))
    exp_t = _golden.get("_times", {})
    units = _units(which)
    state = {"units": units, "done": {}, "factor": 1.5, "running": None}
    if reset:
        for p in (STATE, CACHE):
            if os.path.exists(p):
                os.remove(p)
    elif budget and os.path.exists(STATE):
        with open(STATE) as f:
            old = json.load(f)
        if old.get("units") == units:
            state = old
    _cache = None
    _prepare()
    if state.get("running"):
        u = state["running"]
        print(f"!! unit {u} did not finish last call (killed by the container time limit?) "
              f"- marked TIMEOUT; run it alone: SECTIONS = ['{u}'], BUDGET_S = None", flush=True)
        state["done"][u] = [False, "TIMEOUT: killed before it finished"]
        state["running"] = None
    todo = [u for u in units if u not in state["done"]]
    if state["done"]:
        print(f"continuing: {len(state['done'])}/{len(units)} units already done", flush=True)
    measured, ran = {}, 0
    for u in todo:
        est = exp_t.get(u, 1.0) * state["factor"]
        if budget and ran and (time.time() - t_start) + est > budget:
            break
        print(f"== {u}. {_title(u)}", flush=True)
        tempfile._name_sequence = _Names()   # per unit: same temp paths in any selection
        if budget:
            state["running"] = u
            _save_state(state)
        t0 = time.time()
        try:
            msg = _run_unit(u)
            state["done"][u] = [True, msg]
            print(f"   OK  {msg}  [{time.time() - t0:.1f}s]", flush=True)
        except Exception as e:
            state["done"][u] = [False, f"{type(e).__name__}: {str(e)[:500]}"]
            print(f"   FAIL {type(e).__name__}: {e}  [{time.time() - t0:.1f}s]", flush=True)
            if not isinstance(e, AssertionError):
                print(traceback.format_exc(limit=4))
        dt = time.time() - t0
        measured[u] = round(dt, 3)
        ran += 1
        if exp_t.get(u, 0) >= 0.3:             # learn how fast this machine is
            state["factor"] = round(0.5 * state["factor"] + 0.5 * dt / exp_t[u], 3)
        state["running"] = None
        _clean()
        if budget:
            _save_state(state)
    if record:
        with open(GOLDEN_PATH, "w") as f:
            json.dump(_golden, f, sort_keys=True, separators=(",", ":"))
        print(f"golden.json: {len(_golden)} records")
    if times:                                   # replay timings for the budget
        _golden["_times"] = measured
        with open(GOLDEN_PATH, "w") as f:
            json.dump(_golden, f, sort_keys=True, separators=(",", ":"))
        print(f"golden.json: unit times stored ({len(measured)})")
    left = [u for u in units if u not in state["done"]]
    if left:
        print(f"PAUSED: {len(units) - len(left)}/{len(units)} units done, {len(left)} left "
              f"({time.time() - t_start:.1f}s this call, speed x{state['factor']}) - run again to continue")
        return None
    bad = [u for u in units if not state["done"][u][0]]
    for p in (STATE, CACHE):                    # finished: the next call starts over
        if budget and os.path.exists(p):
            os.remove(p)
    if len(state["done"]) > ran:
        print("summary:")
        for u in units:
            ok, msg = state["done"][u]
            print(f"   {u:>8} {'OK  ' if ok else 'FAIL'} {msg[:150]}")
    print(("ALL OK" if not bad else "FAILED: " + ", ".join(bad))
          + f"  ({len(units)} units, Python {sys.version.split()[0]})")
    return not bad


if __name__ == "__main__":
    sel = [a for a in sys.argv[1:] if a[:1].isdigit()]
    if "--record" in sys.argv:                  # gcc results, then replay unit times
        ok = main(sel or None, record=True)
        ok = ok and main(sel or None, times=True)
    else:
        ok = main(sel or None, times="--times" in sys.argv)
    sys.exit(0 if ok else 1)
