#!/usr/bin/env python3
"""TCC-compatible compiler/linker/runner driver for otcc_py + PyELF.

Supports standard tcc/gcc flags:
  -S                 Compile .c -> readable Python source (.py in cwd, or stdout with -o -)
  -c                 Compile .c -> PYELF1 relocatable object (.o in cwd, ET_REL)
  -shared            Build PYELF1 shared library (.so, ET_DYN) from 1+ .c or .o inputs
  -o FILE            Output file (.o, .so, .py standalone, or executable PYELF1)
  -I DIR             Include search directory
  -L DIR             Library search directory (for -lNAME)
  -l NAME            Link against lib<NAME>.so (dynamic DT_NEEDED) or lib<NAME>.a / <NAME>.o
  -D MACRO[=VAL]     Define preprocessor macro
  -U MACRO           Undefine preprocessor macro
  -soname NAME       Set DT_SONAME of shared library (also -Wl,-soname,NAME)
  -Wl,-rpath,DIR     Add runtime library search path (DT_RPATH; also -rpath DIR)
  -run FILE [ARGS]   Compile, link in memory, and execute FILE with ARGS as argv[1:]
  -v / --version     Print version and exit
  -fsanitize=address / --asan, --trap, -z / --no-z, --use-libpy
  -fPIC, -O*, -Wall, -Wextra, -w, -g, -std=*, -rdynamic, -nostdlib (tcc/gcc compat)
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

TOOLS_DIR = Path(__file__).resolve().parent
ROOT_DIR = TOOLS_DIR.parent
OTCC = ROOT_DIR / "otcc_py.py"
VERSION = "otcc_cc 0.1 (otcc_py + PyELF1)"

# Built-in system libraries whose APIs are provided by otcc_rt / LibPy
_BUILTIN_LIBS = frozenset({"m", "c", "dl", "pthread", "rt"})

sys.path.insert(0, str(TOOLS_DIR))
import pyelf  # noqa: E402


def _run_otcc(args: list[str], stdin_bytes: bytes | None = None) -> str:
    r = subprocess.run([sys.executable, str(OTCC)] + args, input=stdin_bytes, capture_output=True)
    if r.returncode != 0:
        err = r.stderr.decode("utf-8", "replace").strip()
        raise SystemExit(f"otcc_cc: error: compilation failed:\n{err}")
    return r.stdout.decode("utf-8")


def _compile_c_to_obj(
    c_path: Path,
    *,
    otcc_flags: list[str],
    shared: bool = False,
    soname: str | None = None,
    mod_name: str | None = None,
    stdin_cache: list[bytes] | None = None,
) -> dict[str, Any]:
    if str(c_path) == "-":
        if stdin_cache is not None and stdin_cache:
            c_bytes = stdin_cache[0]
        else:
            c_bytes = sys.stdin.buffer.read()
            if stdin_cache is not None:
                stdin_cache.append(c_bytes)
        name = mod_name or "stdin"
        args = ["-c"] + otcc_flags
    else:
        if not c_path.is_file():
            raise SystemExit(f"otcc_cc: error: file '{c_path}' not found")
        c_bytes = c_path.read_bytes()
        name = mod_name or c_path.stem
        args = ["-c", "--src", str(c_path)] + otcc_flags
    py_src = _run_otcc(args, stdin_bytes=c_bytes)
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as tf:
        tf.write(py_src)
        tmp_py = Path(tf.name)
    try:
        return pyelf.pack_mod(tmp_py, name=name, shared=shared, soname=soname)
    finally:
        tmp_py.unlink(missing_ok=True)


def _build_rt_archive(rt_flags: list[str]) -> dict[str, Any]:
    py_src = _run_otcc(["--emit-rt"] + rt_flags)
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as tf:
        tf.write(py_src)
        tmp_py = Path(tf.name)
    try:
        return pyelf.pack_rt(tmp_py, asan=1 if "--asan" in rt_flags else 0)
    finally:
        tmp_py.unlink(missing_ok=True)


def _resolve_lib(name: str, lib_dirs: list[Path], *, static: bool) -> tuple[str, Path | None]:
    """Find lib<name>.so or <name>.o in -L dirs, or accept built-in libc/libm."""
    search = lib_dirs + [Path.cwd()]
    order = [f"lib{name}.a", f"{name}.o", f"lib{name}.so"] if static else [f"lib{name}.so", f"lib{name}.a", f"{name}.o"]
    for d in search:
        for fname in order:
            p = d / fname
            if p.is_file():
                kind = "shared" if fname.endswith(".so") else "object"
                return kind, p
    if name in _BUILTIN_LIBS:
        return "builtin", None
    raise SystemExit(f"otcc_cc: error: library '{name}' not found")


def _main_impl(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(__doc__.strip())
        return 0

    emit_asm = False
    compile_only = False
    shared = False
    static = False
    run_mode = False
    compress = True  # compact PYELF1Z by default (can pass --no-z for plain JSON)
    out_path: Path | None = None
    soname: str | None = None
    inputs: list[Path] = []
    libs: list[str] = []
    lib_dirs: list[Path] = []
    rpaths: list[str] = []
    inc_dirs: list[str] = []
    defines: list[str] = []
    undefs: list[str] = []
    asan = False
    use_libpy = False
    trap = False
    run_args: list[str] = []

    i = 0
    while i < len(args):
        a = args[i]
        if a == "--":
            run_args = args[i + 1:]
            break
        elif a in ("-v", "--version"):
            print(VERSION)
            return 0
        elif a == "-S":
            emit_asm = True; i += 1
        elif a == "-c":
            compile_only = True; i += 1
        elif a == "-shared":
            shared = True; i += 1
        elif a == "-static":
            static = True; i += 1
        elif a == "-run":
            run_mode = True; i += 1
        elif a == "-z":
            compress = True; i += 1
        elif a == "--no-z":
            compress = False; i += 1
        elif a == "-o":
            if i + 1 >= len(args):
                raise SystemExit("otcc_cc: error: missing filename after '-o'")
            out_path = Path(args[i + 1]); i += 2
        elif a.startswith("-o") and len(a) > 2:
            out_path = Path(a[2:]); i += 1
        elif a == "-I":
            inc_dirs.append(args[i + 1]); i += 2
        elif a.startswith("-I") and len(a) > 2:
            inc_dirs.append(a[2:]); i += 1
        elif a == "-L":
            lib_dirs.append(Path(args[i + 1])); i += 2
        elif a.startswith("-L") and len(a) > 2:
            lib_dirs.append(Path(a[2:])); i += 1
        elif a == "-l":
            libs.append(args[i + 1]); i += 2
        elif a.startswith("-l") and len(a) > 2:
            libs.append(a[2:]); i += 1
        elif a == "-D":
            defines.append(args[i + 1]); i += 2
        elif a.startswith("-D") and len(a) > 2:
            defines.append(a[2:]); i += 1
        elif a == "-U":
            undefs.append(args[i + 1]); i += 2
        elif a.startswith("-U") and len(a) > 2:
            undefs.append(a[2:]); i += 1
        elif a == "-soname":
            soname = args[i + 1]; i += 2
        elif a.startswith("-soname="):
            soname = a.split("=", 1)[1]; i += 1
        elif a == "-rpath":
            rpaths.append(args[i + 1]); i += 2
        elif a.startswith("-rpath="):
            rpaths.append(a.split("=", 1)[1]); i += 1
        elif a == "-x":
            i += 2  # accept -x c
        elif a.startswith("-x") and len(a) > 2:
            i += 1  # accept -xc
        elif a == "-B":
            i += 2  # accept tcc -B <dir>
        elif a.startswith("-B") and len(a) > 2:
            i += 1
        elif a.startswith("-Wl,"):
            wl = a[4:].split(",")
            j = 0
            while j < len(wl):
                if wl[j] == "-rpath" and j + 1 < len(wl):
                    rpaths.append(wl[j + 1]); j += 2
                elif wl[j].startswith("-rpath="):
                    rpaths.append(wl[j].split("=", 1)[1]); j += 1
                elif wl[j] == "-soname" and j + 1 < len(wl):
                    soname = wl[j + 1]; j += 2
                elif wl[j].startswith("-soname="):
                    soname = wl[j].split("=", 1)[1]; j += 1
                else:
                    j += 1
            i += 1
        elif a in ("-fsanitize=address", "--asan"):
            asan = True; i += 1
        elif a in ("--trap", "-ftrapv"):
            trap = True; i += 1
        elif a == "--use-libpy":
            use_libpy = True; i += 1
        elif (
            a in ("-fPIC", "-fpic", "-Wall", "-Wextra", "-w", "-g", "-rdynamic", "-nostdlib", "-pthread", "-pipe")
            or a.startswith(("-O", "-std=", "-W", "-f"))
        ):
            i += 1
        elif a == "-":
            inputs.append(Path("-")); i += 1
            if run_mode:
                if i < len(args) and args[i] == "--":
                    i += 1
                run_args = args[i:]
                break
        elif a.startswith("-"):
            raise SystemExit(f"otcc_cc: error: invalid option -- '{a}'")
        else:
            inputs.append(Path(a)); i += 1
            if run_mode:
                # Standard TCC semantics: first file after -run is the run target,
                # all following tokens are passed as argv[1:] to main().
                if i < len(args) and args[i] == "--":
                    i += 1
                run_args = args[i:]
                break

    if not inputs:
        raise SystemExit("otcc_cc: error: no input files")

    otcc_flags: list[str] = []
    for d in inc_dirs:
        otcc_flags.extend(["-I", d])
    for d in defines:
        otcc_flags.extend(["-D", d])
    for u in undefs:
        otcc_flags.extend(["-U", u])
    if asan:
        otcc_flags.append("--asan")
    if trap:
        otcc_flags.append("--trap")

    rt_flags = ["--asan"] if asan else []
    stdin_cache: list[bytes] = []

    # Mode 0: -S (emit readable Python "assembly")
    if emit_asm:
        if len(inputs) > 1 and out_path is not None:
            raise SystemExit("otcc_cc: error: cannot specify -o with -S and multiple files")
        for inp in inputs:
            if str(inp) == "-":
                c_bytes = sys.stdin.buffer.read()
                src_args = ["-c"]
                default_dst = Path("-")
            else:
                if not inp.is_file():
                    raise SystemExit(f"otcc_cc: error: file '{inp}' not found")
                c_bytes = inp.read_bytes()
                src_args = ["-c", "--src", str(inp)]
                default_dst = Path(inp.name).with_suffix(".py")
            py_src = _run_otcc(src_args + otcc_flags, stdin_bytes=c_bytes)
            dst = out_path or default_dst
            if str(dst) == "-":
                sys.stdout.write(py_src)
            else:
                dst.write_text(py_src, encoding="utf-8")
        return 0

    # Mode 1: -c (compile only -> .o ET_REL in cwd by default, matching tcc/gcc)
    if compile_only:
        if len(inputs) > 1 and out_path is not None:
            raise SystemExit("otcc_cc: error: cannot specify -o with -c and multiple files")
        for inp in inputs:
            default_dst = Path("a.o") if str(inp) == "-" else Path(inp.name).with_suffix(".o")
            dst = out_path or default_dst
            obj = _compile_c_to_obj(inp, otcc_flags=otcc_flags, shared=False, stdin_cache=stdin_cache)
            pyelf.save_pyelf(obj, dst, compress=compress)
        return 0

    # Mode 2: -shared (build .so ET_DYN from 1 or more .c / .o inputs)
    if shared:
        first = inputs[0]
        default_so = Path("a.so") if (str(first) == "-" or len(inputs) > 1) else Path(f"lib{first.stem}.so")
        dst = out_path or default_so
        sn = soname or dst.name
        mod_name = dst.stem
        if mod_name.startswith("lib"):
            mod_name = mod_name[3:]
        objs: list[dict[str, Any]] = []
        for inp in inputs:
            if str(inp) == "-" or inp.suffix == ".c":
                objs.append(_compile_c_to_obj(inp, otcc_flags=otcc_flags, shared=False, stdin_cache=stdin_cache))
            else:
                objs.append(pyelf.load_pyelf(inp))
        sh_obj = pyelf.merge_objects_to_shared(objs, soname=sn, name=mod_name)
        pyelf.save_pyelf(sh_obj, dst, compress=compress)
        return 0

    # Mode 3: Link (and optionally -run in memory)
    static_objs: list[dict[str, Any]] = []
    shared_objs: list[dict[str, Any]] = []
    extra_lib_dirs: list[Path] = list(lib_dirs)

    for inp in inputs:
        if str(inp) == "-" or inp.suffix == ".c":
            static_objs.append(_compile_c_to_obj(inp, otcc_flags=otcc_flags, shared=False, stdin_cache=stdin_cache))
        else:
            if not inp.is_file():
                raise SystemExit(f"otcc_cc: error: file '{inp}' not found")
            loaded = pyelf.load_pyelf(inp)
            if loaded.get("kind") == "shared":
                shared_objs.append(loaded)
                extra_lib_dirs.append(inp.resolve().parent)
            else:
                static_objs.append(loaded)

    for lname in libs:
        lkind, lpath = _resolve_lib(lname, lib_dirs, static=static)
        if lkind == "builtin" or lpath is None:
            continue
        loaded = pyelf.load_pyelf(lpath)
        if lkind == "shared" or loaded.get("kind") == "shared":
            shared_objs.append(loaded)
            extra_lib_dirs.append(lpath.resolve().parent)
        else:
            static_objs.append(loaded)

    rt_arch = None if (use_libpy and not asan) else _build_rt_archive(rt_flags)
    exe_obj, standalone_py, _ = pyelf.link_objects(
        rt_arch, static_objs, shared_libs=shared_objs, rpath=rpaths,
        use_libpy=(use_libpy and not asan),
    )

    if run_mode:
        return pyelf.exec_pyelf_obj(
            exe_obj, run_args, origin_dir=Path.cwd(), display_name="<otcc_cc -run>",
            extra_lib_dirs=extra_lib_dirs,
        )

    dst = out_path or Path("a.out")
    exe_obj["name"] = dst.name
    if dst.suffix == ".py":
        if exe_obj.get("needed"):
            raise SystemExit("otcc_cc: error: cannot emit standalone .py when dynamically linked with .so; use -o <app> (PyELF) or -static")
        dst.write_text(standalone_py, encoding="utf-8")
    else:
        pyelf.save_pyelf(exe_obj, dst, compress=compress)
    return 0


def main(argv: list[str] | None = None) -> int:
    try:
        return _main_impl(argv)
    except (FileNotFoundError, KeyError, ValueError, RuntimeError) as exc:
        msg = exc.args[0] if isinstance(exc, KeyError) and exc.args else str(exc)
        raise SystemExit(f"otcc_cc: error: {msg}") from None


if __name__ == "__main__":
    raise SystemExit(main())
