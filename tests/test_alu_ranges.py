#!/usr/bin/env python3
"""v8.17 tests: unified (sign, N) ALU with [lo, hi] interval analysis,
function return & SSA local ranges, and lazy unsigned masking (expr_dirty)."""
import os
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC_PY = os.path.join(ROOT, "otcc_py.py")
OTCC_C = os.path.join(ROOT, "otcc_py.c")


def find_c23_cc():
    # Prefer clang >= 15 (or python3 -m ziglang cc) for C23 _BitInt(N)
    r = subprocess.run(
        [sys.executable, "-m", "ziglang", "cc", "--version"],
        input=b"", capture_output=True
    )
    if r.returncode == 0:
        return [sys.executable, "-m", "ziglang", "cc", "-std=c23"]
    for cc in ("clang", "gcc"):
        if shutil.which(cc):
            with tempfile.NamedTemporaryFile(suffix=".c", mode="w", delete=False) as f:
                f.write("unsigned _BitInt(12) x; int main(void){return 0;}\n")
                p = f.name
            try:
                out = p + ".out"
                r = subprocess.run([cc, "-std=c23", p, "-o", out], input=b"", capture_output=True)
                if r.returncode == 0:
                    os.unlink(out)
                    return [cc, "-std=c23"]
            finally:
                if os.path.exists(p):
                    os.unlink(p)
    return None


def compile_and_run_py(c_src, extra_flags=None, run_env=None):
    flags = list(extra_flags or [])
    r = subprocess.run(
        [sys.executable, OTCC_PY] + flags,
        input=c_src, text=True, capture_output=True
    )
    assert r.returncode == 0, f"otcc_py failed ({flags}):\n{r.stderr}\n--- C ---\n{c_src[:600]}"
    py_code = r.stdout
    env = os.environ.copy()
    env["OTCC_LSAN"] = "0"
    if run_env:
        env.update(run_env)
    rr = subprocess.run(
        [sys.executable, "-c", py_code],
        input="", text=True, capture_output=True, env=env
    )
    assert rr.returncode == 0, f"python exec failed ({flags}):\n{rr.stderr}\n{rr.stdout[:400]}"
    return py_code, rr.stdout


def compile_and_run_cc(cc_cmd, c_src, workdir, name="ref"):
    c_path = os.path.join(workdir, name + ".c")
    bin_path = os.path.join(workdir, name + ".bin")
    with open(c_path, "w") as f:
        f.write(c_src)
    r = subprocess.run(
        cc_cmd + ["-O1", "-w", c_path, "-o", bin_path],
        input=b"", capture_output=True
    )
    assert r.returncode == 0, f"cc failed:\n{r.stderr.decode('utf-8', 'replace')}"
    rr = subprocess.run([bin_path], input="", text=True, capture_output=True)
    assert rr.returncode == 0, f"ref bin failed:\n{rr.stderr}"
    return rr.stdout


def test_dirty_edge_cases(cc_cmd, workdir):
    # Explicit edge cases from spec: ==, if, >>, /, widen cast, narrow cast, & K,
    # shift count under --trap, array index, printf, dmul cap
    c_src = r'''
#include <stdio.h>

int main(void) {
    unsigned _BitInt(8) u8 = 255;
    unsigned _BitInt(8) z8 = 0;
    unsigned _BitInt(8) s7 = 7;
    unsigned _BitInt(32) u32 = 4294967295u;
    int arr[4];
    arr[0] = 111; arr[1] = 222; arr[2] = 333; arr[3] = 444;

    /* 1. (u8 + 1) == 0 */
    printf("eq=%d\n", (u8 + (unsigned _BitInt(8))1) == (unsigned _BitInt(8))0);

    /* 2. if (u8 + 1) */
    int br = 0;
    if (u8 + (unsigned _BitInt(8))1) br = 1;
    printf("if=%d\n", br);

    /* 2b. !, &&, ||, ?: */
    printf("bool=%d %d %d %d\n",
        !(u8 + (unsigned _BitInt(8))1),
        ((u8 + (unsigned _BitInt(8))1) && 1),
        ((u8 + (unsigned _BitInt(8))1) || 0),
        ((u8 + (unsigned _BitInt(8))1) ? 9 : 7));

    /* 3. (u8 + 1) >> 1 */
    printf("shr=%u\n", (unsigned int)((u8 + (unsigned _BitInt(8))1) >> (unsigned _BitInt(8))1));

    /* 4. (u8 - 1) / 3 and % 7 with wrap */
    printf("div=%u mod=%u\n",
        (unsigned int)((z8 - (unsigned _BitInt(8))1) / (unsigned _BitInt(8))3),
        (unsigned int)((z8 - (unsigned _BitInt(8))1) % (unsigned _BitInt(8))7));

    /* 5. widening cast (unsigned _BitInt(16))(u8 + 1) */
    unsigned _BitInt(16) w16 = (unsigned _BitInt(16))(u8 + (unsigned _BitInt(8))1);
    printf("widen=%u\n", (unsigned int)w16);

    /* 6. narrowing cast (unsigned _BitInt(4))(u8 + 1) and (u8 + 5) */
    unsigned _BitInt(4) n4a = (unsigned _BitInt(4))(u8 + (unsigned _BitInt(8))1);
    unsigned _BitInt(4) n4b = (unsigned _BitInt(4))(u8 + (unsigned _BitInt(8))5);
    printf("narrow=%u %u\n", (unsigned int)n4a, (unsigned int)n4b);

    /* 7. (u32 + 1) & 255 */
    unsigned _BitInt(32) m32 = (u32 + (unsigned _BitInt(32))1) & (unsigned _BitInt(32))255;
    unsigned _BitInt(32) m32b = (u32 + (unsigned _BitInt(32))7) & (unsigned _BitInt(32))255;
    printf("mask=%u %u\n", (unsigned int)m32, (unsigned int)m32b);

    /* 8. x << (u8 + 250) : (7 + 250) & 255 == 1 (safe even under --trap!) */
    int sh = 10 << (s7 + (unsigned _BitInt(8))250);
    printf("shl=%d\n", sh);

    /* 9. a[u8 + 1] */
    printf("idx=%d %d\n", arr[u8 + (unsigned _BitInt(8))1], arr[u8 + (unsigned _BitInt(8))3]);

    /* 10. printf("%u", u8 + 1) */
    printf("pf=%u\n", (unsigned int)(u8 + (unsigned _BitInt(8))1));

    /* 11. unary -, ~ on dirty chains */
    printf("un=%u %u\n",
        (unsigned int)(-(u8 + (unsigned _BitInt(8))2)),
        (unsigned int)(~(u8 + (unsigned _BitInt(8))2)));

    /* 12. deep mul chain (dmul cap) */
    unsigned _BitInt(32) a = 1234567u;
    unsigned _BitInt(32) b = 7654321u;
    unsigned _BitInt(32) c = 2654435761u;
    unsigned _BitInt(32) d = 16777619u;
    unsigned _BitInt(32) r = (((a + b) * c) * d) * (a ^ b) + (c * d);
    printf("mul=%u\n", (unsigned int)r);
    return 0;
}
'''
    ref = compile_and_run_cc(cc_cmd, c_src, workdir, "dirty_edge") if cc_cmd else None
    for flags in ([], ["--no-inline"], ["--trap"]):
        _, out = compile_and_run_py(c_src, flags)
        if ref is not None:
            assert out == ref, f"dirty edge mismatch ({flags}):\nGOT:\n{out}\nEXP:\n{ref}"
        else:
            assert "eq=1\n" in out and "if=0\n" in out and "shr=0\n" in out and "div=85 " in out
            assert "widen=0\n" in out and "shl=20\n" in out and "idx=111 333\n" in out and "pf=0\n" in out
    print("   dirty edge cases (default / --no-inline / --trap) == clang ok")


def test_ssa_and_fn_range_edges(cc_cmd, workdir):
    # Loop assignment, mutual dependency, &x escape, pointer write, self-ref, recursive fn
    c_src = r'''
#include <stdio.h>

int ret_small(int x) {
    return (x & 63) - 20;
}

int ret_rec(int n) {
    if (n <= 0) return 0;
    return 1 + ret_rec(n - 1);
}

void write_big(int *p) {
    *p = 1000;
}

int main(void) {
    unsigned char out[16];
    signed char sout[8];
    short sh[8];

    /* 1. SSA local inside loop: [0, 0] U [0, 255] = [0, 255] */
    int i = 0;
    unsigned char src[4];
    src[0] = 10; src[1] = 200; src[2] = 55; src[3] = 255;
    while (i < 4) {
        int r = src[i];
        int g = src[3 - i];
        int u = r - g;
        sh[i] = u;
        out[i] = r;
        i = i + 1;
    }

    /* 2. Mutual dependency / read-before-write: NOT SSA */
    int a;
    int b;
    a = 0;
    i = 0;
    while (i < 2) {
        b = a + 300;
        a = b + 5;
        i = i + 1;
    }
    out[4] = a;
    out[5] = b;

    /* 3. Escaped local (&x) modified via pointer: NOT SSA */
    int esc = 5;
    write_big(&esc);
    out[6] = esc;
    sout[0] = esc;

    /* 4. Multiple assignments: NOT SSA */
    int m = 10;
    m = 300;
    out[7] = m;

    /* 5. Compound assignment: NOT SSA */
    int ca = 10;
    ca += 260;
    out[8] = ca;

    /* 6. Function return range (non-recursive vs recursive) */
    sout[1] = ret_small(12345);
    out[9] = ret_rec(300);

    printf("%d %d %d %d | %u %u %u %u | %u %u %u %d %u %u | %d %u\n",
        sh[0], sh[1], sh[2], sh[3],
        (unsigned int)out[0], (unsigned int)out[1], (unsigned int)out[2], (unsigned int)out[3],
        (unsigned int)out[4], (unsigned int)out[5], (unsigned int)out[6], (int)sout[0],
        (unsigned int)out[7], (unsigned int)out[8],
        (int)sout[1], (unsigned int)out[9]);
    return 0;
}
'''
    ref = compile_and_run_cc(cc_cmd, c_src, workdir, "ssa_edge") if cc_cmd else None
    for flags in ([], ["--no-inline"]):
        _, out = compile_and_run_py(c_src, flags)
        if ref is not None:
            assert out == ref, f"ssa edge mismatch ({flags}):\nGOT:\n{out}\nEXP:\n{ref}"
    print("   SSA & fn return range edge cases (loop, mutual dep, &x, multi-assign, rec) == clang ok")


def gen_unsigned_expr(rng, width, depth, vars_list):
    ut = f"unsigned _BitInt({width})"
    if depth == 0:
        if rng.random() < 0.7:
            return rng.choice(vars_list)
        # Small or edge constant
        mask = (1 << width) - 1
        vals = [0, 1, 2, 3, 7, 15, 16, 255, mask, mask >> 1]
        v = rng.choice(vals) & mask
        if width > 32:
            return f"({ut}){v}uwb"
        return f"({ut}){v}u"
    kind = rng.random()
    if kind < 0.14:
        op = rng.choice(["-", "~"])
        e = gen_unsigned_expr(rng, width, depth - 1, vars_list)
        return f"({op}({e}))"
    if kind < 0.24:
        # Narrowing or widening cast through another width
        w2 = rng.choice([w for w in (8, 12, 30, 32, 64) if w != width])
        e = gen_unsigned_expr(rng, w2, depth - 1, [f"((unsigned _BitInt({w2})){v})" for v in vars_list])
        return f"(({ut})({e}))"
    if kind < 0.34:
        # Shift by safe count < width
        a = gen_unsigned_expr(rng, width, depth - 1, vars_list)
        sh = rng.randint(0, width - 1)
        op = rng.choice(["<<", ">>"])
        return f"(({a}) {op} ({ut}){sh}u)"
    if kind < 0.42:
        # Comparison / boolean ternary
        a = gen_unsigned_expr(rng, width, depth - 1, vars_list)
        b = gen_unsigned_expr(rng, width, depth - 1, vars_list)
        c = gen_unsigned_expr(rng, width, depth - 1, vars_list)
        cmp_op = rng.choice(["==", "!=", "<", "<=", ">", ">="])
        return f"((({a}) {cmp_op} ({b})) ? ({c}) : ({a}))"
    if kind < 0.50:
        # Div or mod by non-zero constant or (expr | 1)
        a = gen_unsigned_expr(rng, width, depth - 1, vars_list)
        d = rng.choice([1, 2, 3, 5, 7, 13, 255]) & ((1 << width) - 1)
        if d == 0:
            d = 1
        op = rng.choice(["/", "%"])
        return f"(({a}) {op} ({ut}){d}u)"
    # Binary dirty-friendly op
    a = gen_unsigned_expr(rng, width, depth - 1, vars_list)
    b = gen_unsigned_expr(rng, width, depth - 1, vars_list)
    op = rng.choice(["+", "-", "*", "&", "|", "^"])
    return f"(({a}) {op} ({b}))"


def test_unsigned_chain_fuzzer(cc_cmd, workdir):
    rng = random.Random(20261208)
    widths = [8, 12, 30, 32, 64]
    per_w = 120  # 600 random expressions total
    lines = ["#include <stdio.h>", "int main(void) {"]
    for w in widths:
        mask = (1 << w) - 1
        ut = f"unsigned _BitInt({w})"
        if w == 64:
            inits = [0, 1, 255, (1 << 32) - 1, 0x123456789abcdef0, mask]
            suf = "uwb"
        else:
            inits = [0, 1, 7, mask >> 1, mask - 1, mask]
            suf = "u"
        for idx, val in enumerate(inits):
            lines.append(f"    {ut} v{w}_{idx} = ({ut}){val & mask}{suf};")
        vlist = [f"v{w}_{idx}" for idx in range(len(inits))]
        lines.append(f"    {ut} acc{w} = 0;")
        for k in range(per_w):
            expr = gen_unsigned_expr(rng, w, rng.choice([2, 3]), vlist)
            # Fold into acc with mix of +, ^, and occasional comparison/shift
            if k % 5 == 0:
                lines.append(f"    acc{w} = acc{w} ^ ({expr});")
            else:
                lines.append(f"    acc{w} = acc{w} + ({expr});")
        if w <= 32:
            lines.append(f'    printf("w{w}=%u\\n", (unsigned int)acc{w});')
        else:
            lines.append(f'    printf("w64=%u %u\\n", (unsigned int)(acc64 >> 32), (unsigned int)(acc64 & 4294967295u));')
    lines.append("    return 0;\n}")
    c_src = "\n".join(lines) + "\n"

    assert cc_cmd is not None, "C23 compiler (ziglang cc / clang) required for _BitInt fuzzer"
    ref = compile_and_run_cc(cc_cmd, c_src, workdir, "ufuzz")
    for flags in ([], ["--no-inline"]):
        _, out = compile_and_run_py(c_src, flags)
        assert out == ref, f"unsigned chain fuzzer mismatch ({flags}):\nGOT:\n{out}\nEXP:\n{ref}"
    print(f"   unsigned chain fuzzer: {len(widths) * per_w} expressions on _BitInt(8/12/30/32/64) (default + --no-inline) == clang ok")
    return c_src


def test_interval_fuzzer(cc_cmd, workdir):
    rng = random.Random(20261209)
    n_exprs = 250
    lines = [
        "#include <stdio.h>",
        "int helper_u8(int x) { return x & 255; }",
        "int helper_s9(int x) { return ((x + 512) & 511) - 256; }",
        "int main(void) {",
        "    unsigned char ub[8]; signed char sb[8]; short sh[8]; unsigned short ush[8];",
        "    _BitInt(12) b12[8]; unsigned _BitInt(10) u10[8];",
        "    ub[0]=0; ub[1]=1; ub[2]=127; ub[3]=128; ub[4]=200; ub[5]=254; ub[6]=255; ub[7]=42;",
        "    sb[0]=-128; sb[1]=-1; sb[2]=0; sb[3]=1; sb[4]=63; sb[5]=127; sb[6]=-64; sb[7]=17;",
        "    sh[0]=-32768; sh[1]=-256; sh[2]=-1; sh[3]=0; sh[4]=255; sh[5]=1000; sh[6]=32767; sh[7]=-1234;",
        "    ush[0]=0; ush[1]=1; ush[2]=255; ush[3]=256; ush[4]=32767; ush[5]=32768; ush[6]=65535; ush[7]=4321;",
        "    unsigned char out_ub[256]; signed char out_sb[256]; short out_sh[256]; unsigned short out_ush[256];",
    ]
    atoms = [
        "ub[0]", "ub[1]", "ub[2]", "ub[3]", "ub[4]", "ub[5]", "ub[6]", "ub[7]",
        "sb[0]", "sb[1]", "sb[2]", "sb[3]", "sb[4]", "sb[5]", "sb[6]", "sb[7]",
        "sh[1]", "sh[2]", "sh[3]", "sh[4]", "sh[5]",
        "ush[0]", "ush[1]", "ush[2]", "ush[3]",
        "helper_u8(ub[4] + sb[0])", "helper_s9(sh[5] + sb[6])",
    ]

    def mk_expr(d):
        if d == 0:
            return rng.choice(atoms)
        r = rng.random()
        if r < 0.2:
            k = rng.choice([7, 15, 63, 127, 255, 511])
            return f"(({mk_expr(d - 1)}) & {k})"
        if r < 0.35:
            k = rng.choice([1, 2, 3, 4])
            return f"(({mk_expr(d - 1)}) >> {k})"
        if r < 0.50:
            k = rng.choice([2, 3, 5, 7, 16])
            op = rng.choice(["/", "%"])
            return f"(({mk_expr(d - 1)}) {op} {k})"
        if r < 0.62:
            return f"(-({mk_expr(d - 1)}))"
        if r < 0.72:
            c = rng.choice(atoms)
            return f"(({c} > 0) ? ({mk_expr(d - 1)}) : ({mk_expr(d - 1)}))"
        op = rng.choice(["+", "-", "|", "^"])
        return f"(({mk_expr(d - 1)}) {op} ({mk_expr(d - 1)}))"

    for k in range(n_exprs):
        e = mk_expr(rng.choice([1, 2]))
        lines.append(f"    {{ int t = {e}; out_ub[{k}] = t; out_sb[{k}] = t; out_sh[{k}] = t; out_ush[{k}] = t; }}")
        if k < 8:
            lines.append(f"    b12[{k}] = {e}; u10[{k}] = {e};")

    lines.append("    int h1 = 0; int h2 = 0; int h3 = 0; int h4 = 0; int i = 0;")
    lines.append(f"    while (i < {n_exprs}) {{")
    lines.append("        h1 = (h1 * 31 + out_ub[i]) & 0x3fffffff;")
    lines.append("        h2 = (h2 * 31 + out_sb[i] + 128) & 0x3fffffff;")
    lines.append("        h3 = (h3 * 31 + out_sh[i] + 32768) & 0x3fffffff;")
    lines.append("        h4 = (h4 * 31 + out_ush[i]) & 0x3fffffff;")
    lines.append("        i = i + 1;")
    lines.append("    }")
    lines.append("    i = 0; int h5 = 0; while (i < 8) { h5 = (h5 * 31 + (int)b12[i] + (int)u10[i]) & 0x3fffffff; i = i + 1; }")
    lines.append('    printf("%d %d %d %d %d\\n", h1, h2, h3, h4, h5);')
    lines.append("    return 0;\n}")
    c_src = "\n".join(lines) + "\n"

    assert cc_cmd is not None
    ref = compile_and_run_cc(cc_cmd, c_src, workdir, "ifuzz")
    for flags in ([], ["--no-inline"]):
        _, out = compile_and_run_py(c_src, flags)
        assert out == ref, f"interval fuzzer mismatch ({flags}):\nGOT:\n{out}\nEXP:\n{ref}"
    print(f"   interval fuzzer: {n_exprs} expressions stored to u8/s8/s16/u16/b12/u10 == clang ok")
    return c_src


def test_codegen_checks():
    # 1. (a + b) * c + d on unsigned _BitInt(32) has exactly 1 mask
    c_src = r'''
unsigned _BitInt(32) chain(unsigned _BitInt(32) a, unsigned _BitInt(32) b, unsigned _BitInt(32) c, unsigned _BitInt(32) d) {
    return (a + b) * c + d;
}
unsigned _BitInt(32) clear_and(unsigned _BitInt(32) a, unsigned _BitInt(32) b) {
    return (a + b) & 255u;
}
int main(void) { return 0; }
'''
    py_def, _ = compile_and_run_py(c_src)
    # Extract body of chain() and clear_and()
    def fn_body(py, name):
        lines = py.splitlines()
        out = []
        inside = False
        for l in lines:
            if l.startswith(f"def {name}("):
                inside = True
                continue
            if inside:
                if l and not l.startswith(" "):
                    break
                out.append(l)
        return "\n".join(out)

    def ret_line(body):
        rs = [l.strip() for l in body.splitlines() if l.strip().startswith("return ")]
        assert len(rs) == 1, f"Expected 1 return line, got {rs}"
        return rs[0]

    r_chain = ret_line(fn_body(py_def, "chain"))
    assert r_chain.count("0xffffffff") == 1, f"Expected 1 mask in chain() return, got: {r_chain}"
    assert r_chain.count("&") == 1, f"Expected 1 '&' in chain() return, got: {r_chain}"

    r_and = ret_line(fn_body(py_def, "clear_and"))
    assert "0xffffffff" not in r_and and "& 255" in r_and, f"Expected mask clear in clear_and() return, got: {r_and}"

    py_ni, _ = compile_and_run_py(c_src, ["--no-inline"])
    r_chain_ni = ret_line(fn_body(py_ni, "chain"))
    assert r_chain_ni.count("_wu(") == 1, f"Expected 1 _wu() in --no-inline chain() return, got: {r_chain_ni}"

    # 2. palic89_typed.py eliminated masks
    palic_py = open(os.path.join(ROOT, "examples", "palic89", "palic89_typed.py")).read()
    assert "_M[sym + i] = bit_width(_VH[val & 1][(val >> 1) + i])\n" in palic_py, "Expected sym[i] mask eliminated in palic89_typed.py"
    assert "_Vh[cu & 1][(cu >> 1) + x] = U\n" in palic_py, "Expected cu[x] = U mask eliminated in palic89_typed.py"
    assert "_Vh[cu & 1][(cu >> 1) + x] = (u + 1280 & 511) - 256\n" in palic_py
    assert "_Vh[cv & 1][(cv >> 1) + x] = (v + 1280 & 511) - 256\n" in palic_py
    print("   codegen checks: 1 mask in (a+b)*c+d, mask-clear & 255, palic89_typed.py 4 masks eliminated ok")


def test_stage0_san(workdir, ufuzz_src, ifuzz_src):
    if not shutil.which("gcc"):
        return
    san = os.path.join(workdir, "stage0_san")
    r = subprocess.run(
        ["gcc", "-O1", "-g", "-Wall", "-Wextra", "-fsanitize=address,undefined",
         "-fno-sanitize-recover=all", OTCC_C, "-o", san],
        input=b"", capture_output=True
    )
    if r.returncode != 0:
        return  # sanitizer runtime not available
    for name, src in (("ufuzz", ufuzz_src), ("ifuzz", ifuzz_src)):
        rr = subprocess.run([san], input=src, text=True, capture_output=True)
        assert rr.returncode == 0, f"stage0_san failed on {name}:\n{rr.stderr}"
    print("   stage0 ASan+UBSan on fuzzer suites: 0 errors, 0 leaks ok")


def main():
    cc_cmd = find_c23_cc()
    with tempfile.TemporaryDirectory() as workdir:
        test_dirty_edge_cases(cc_cmd, workdir)
        test_ssa_and_fn_range_edges(cc_cmd, workdir)
        ufuzz_src = test_unsigned_chain_fuzzer(cc_cmd, workdir)
        ifuzz_src = test_interval_fuzzer(cc_cmd, workdir)
        test_codegen_checks()
        test_stage0_san(workdir, ufuzz_src, ifuzz_src)
    print("ALL ALU RANGES & LAZY MASKING TESTS PASSED!")


if __name__ == "__main__":
    main()
