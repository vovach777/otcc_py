"""Expression precedence & codegen fuzzer: compares otcc_py.py against gcc."""
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")

INT32_MIN = -(1 << 31)
INT32_MAX = (1 << 31) - 1

C_PREC = {
    "atom": 15,
    "neg": 14, "!": 14, "~": 14, "uchar": 14, "schar": 14,
    "*": 13, "/": 13, "%": 13,
    "+": 12, "-": 12,
    "<<": 11, ">>": 11,
    "<": 10, "<=": 10, ">": 10, ">=": 10,
    "==": 9, "!=": 9,
    "&": 8, "^": 7, "|": 6,
    "&&": 5, "||": 4, "?:": 3,
}

VECS = [
    (0, 1, -1, 2),
    (-128, 127, 255, -256),
    (32767, -32768, 65535, -17),
    (2147483647, -2147483647, -2147483648, 3),
    (12345, -67890, 0, 15),
    (-1, -2, -3, -4),
    (1000000, -1000000, 1073741823, -1073741824),
    (42, 7, 5, 3),
]
VAR_NAMES = ["a", "b", "c", "d"]
BIN_OPS = ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^",
           "==", "!=", "<", "<=", ">", ">=", "&&", "||"]
UN_OPS = ["neg", "!", "~", "uchar", "schar"]
CONSTS = [0, 1, -1, 2, 3, 5, 7, 15, 16, 31, 127, 128, 255, -128]

# Targeted C-vs-Python precedence traps
ADVERSARIAL = [
    "a & b == c",
    "(a & b) == c",
    "a | b == c",
    "(a | b) == c",
    "a ^ b != c",
    "(a ^ b) != c",
    "a & b < c",
    "(a & b) < c",
    "a | b >= c",
    "a ^ b <= c",
    "a == b == c",
    "a != b != c",
    "a < b < c",
    "a <= b < c",
    "a < b == c",
    "a == (b == c)",
    "!a == b",
    "!(a == b)",
    "!a & b",
    "!a + (b & 255)",
    "!!a",
    "~a & b == c",
    "~(a & b) == c",
    "-(a == b)",
    "-(a ? b : c)",
    "(~a & 255) + (b ? (c & 255) : (d & 255))",
    "a ? b : c ? d : a",
    "(a ? b : c) ? d : a",
    "(a ? b : c) & d",
    "(a ? b : c) == d",
    "(a && b) == (c || d)",
    "a && b || c && d",
    "(a || b) && (c || d)",
    "(unsigned char)a + (unsigned char)b",
    "(unsigned char)(a & b) == (unsigned char)c",
    "(char)a == (char)b",
    "(char)(a | b) ^ (char)c",
    "-(~(a & 255))",
    "~(-((char)a))",
    "(a & 15) << ((b & 3) + 1)",
    "((a & 255) - (b & 255)) - (c & 255)",
    "(a & 255) - ((b & 255) - (c & 255))",
    "(a & 255) - ((b & 255) + (c & 255))",
    "(a & 63) * ((b & 15) + (c & 15))",
    "((a & 63) * (b & 15)) + (c & 15)",
    "((a & 255) | (b & 255)) & ((c & 255) ^ (d & 255))",
    "a & b | c ^ d",
    "a | b & c ^ d",
    "(a ^ b) & (c | d)",
    "((unsigned char)a ^ (unsigned char)b) == 0",
]


def in_i32(x):
    return INT32_MIN <= x <= INT32_MAX


def c_div(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def c_mod(a, b):
    return a - c_div(a, b) * b


def eval_op(op, a, b=None):
    if op == "neg":
        return None if a == INT32_MIN else -a
    if op == "!":
        return 1 if a == 0 else 0
    if op == "~":
        return ~a
    if op == "uchar":
        return a & 0xFF
    if op == "schar":
        v = a & 0xFF
        return v - 256 if v >= 128 else v
    if op == "+":
        r = a + b
        return r if in_i32(r) else None
    if op == "-":
        r = a - b
        return r if in_i32(r) else None
    if op == "*":
        r = a * b
        return r if in_i32(r) else None
    if op == "/":
        if b == 0 or (a == INT32_MIN and b == -1):
            return None
        return c_div(a, b)
    if op == "%":
        if b == 0 or (a == INT32_MIN and b == -1):
            return None
        return c_mod(a, b)
    if op == "<<":
        if b < 0 or b >= 32 or a < 0:
            return None
        r = a << b
        return r if r <= INT32_MAX else None
    if op == ">>":
        if b < 0 or b >= 32:
            return None
        return a >> b
    if op == "&":
        return a & b
    if op == "|":
        return a | b
    if op == "^":
        return a ^ b
    if op == "==":
        return 1 if a == b else 0
    if op == "!=":
        return 1 if a != b else 0
    if op == "<":
        return 1 if a < b else 0
    if op == "<=":
        return 1 if a <= b else 0
    if op == ">":
        return 1 if a > b else 0
    if op == ">=":
        return 1 if a >= b else 0
    if op == "&&":
        return 1 if (a != 0 and b != 0) else 0
    if op == "||":
        return 1 if (a != 0 or b != 0) else 0
    return None


def wrap_c(s, c_prec, parent_prec, is_right=False, avoid_double_minus=False):
    need = (c_prec < parent_prec) or (is_right and c_prec == parent_prec)
    if avoid_double_minus and s.startswith("-"):
        need = True
    return f"({s})" if need else s


def gen_expr(rng, depth):
    if depth == 0:
        if rng.random() < 0.75:
            idx = rng.randrange(4)
            return VAR_NAMES[idx], C_PREC["atom"], [v[idx] for v in VECS]
        k = rng.choice(CONSTS)
        if k < 0:
            return f"({k})", C_PREC["atom"], [k] * len(VECS)
        return str(k), C_PREC["atom"], [k] * len(VECS)
    kind = rng.random()
    if kind < 0.25:
        sub_s, sub_p, sub_v = gen_expr(rng, depth - 1)
        ops = UN_OPS[:]
        rng.shuffle(ops)
        for op in ops:
            res = []
            ok = True
            for x in sub_v:
                r = eval_op(op, x)
                if r is None:
                    ok = False
                    break
                res.append(r)
            if ok:
                p = C_PREC[op]
                cs = wrap_c(sub_s, sub_p, p, is_right=False, avoid_double_minus=(op == "neg"))
                if op == "neg":
                    return f"-{cs}", p, res
                if op == "!":
                    return f"!{cs}", p, res
                if op == "~":
                    return f"~{cs}", p, res
                if op == "uchar":
                    return f"(unsigned char){cs}", p, res
                if op == "schar":
                    return f"(char){cs}", p, res
        return sub_s, sub_p, sub_v
    if kind < 0.37:
        cs, cp, cv = gen_expr(rng, depth - 1)
        ts, tp, tv = gen_expr(rng, depth - 1)
        es, ep, ev = gen_expr(rng, depth - 1)
        res = [tv[i] if cv[i] != 0 else ev[i] for i in range(len(VECS))]
        p = C_PREC["?:"]
        return (
            f"{wrap_c(cs, cp, p + 1)} ? {wrap_c(ts, tp, p)} : {wrap_c(es, ep, p)}",
            p,
            res,
        )
    ls, lp, lv = gen_expr(rng, depth - 1)
    rs, rp, rv = gen_expr(rng, depth - 1)
    ops = BIN_OPS[:]
    rng.shuffle(ops)
    for op in ops:
        res = []
        ok = True
        for i in range(len(VECS)):
            r = eval_op(op, lv[i], rv[i])
            if r is None:
                ok = False
                break
            res.append(r)
        if ok:
            p = C_PREC[op]
            return f"{wrap_c(ls, lp, p, False)} {op} {wrap_c(rs, rp, p, True)}", p, res
    p = C_PREC["^"]
    return (
        f"{wrap_c(ls, lp, p, False)} ^ {wrap_c(rs, rp, p, True)}",
        p,
        [lv[i] ^ rv[i] for i in range(len(VECS))],
    )


def clit(x):
    return "(-2147483647 - 1)" if x == INT32_MIN else str(x)


def run_batch(tmp, name, expr_list):
    lines = ["#include <stdio.h>"]
    chunk = 100
    n = len(expr_list)
    for c0 in range(0, n, chunk):
        c1 = min(c0 + chunk, n)
        lines.append(f"int run_{c0}(int a, int b, int c, int d) {{")
        lines.append("    int h = 1234567;")
        for idx in range(c0, c1):
            lines.append(
                f"    h = (int)(((unsigned int)h ^ (unsigned int)({expr_list[idx]})) * 16777619u);"
            )
        lines.append("    return h;")
        lines.append("}")
    lines.append("int main() {")
    lines.append(f"    int va[{len(VECS)}], vb[{len(VECS)}], vc[{len(VECS)}], vd[{len(VECS)}];")
    for i, (a, b, c, d) in enumerate(VECS):
        lines.append(f"    va[{i}]={clit(a)}; vb[{i}]={clit(b)}; vc[{i}]={clit(c)}; vd[{i}]={clit(d)};")
    lines.append("    int i;")
    lines.append(f"    for (i = 0; i < {len(VECS)}; i++) {{")
    for c0 in range(0, n, chunk):
        lines.append(f'        printf("%d %d %d\\n", {c0}, i, run_{c0}(va[i], vb[i], vc[i], vd[i]));')
    lines.append("    }")
    lines.append("    return 0;")
    lines.append("}")

    c_path = os.path.join(tmp, f"{name}.c")
    bin_path = os.path.join(tmp, f"{name}_gcc")
    py_path = os.path.join(tmp, f"{name}_py.py")
    with open(c_path, "w") as f:
        f.write("\n".join(lines) + "\n")

    subprocess.run(
        ["gcc", "-O1", "-fsanitize=undefined", "-fno-sanitize-recover=all", c_path, "-o", bin_path],
        check=True,
    )
    gcc_out = subprocess.run([bin_path], capture_output=True, text=True, check=True).stdout.splitlines()

    py_code = subprocess.run(
        [sys.executable, OTCC, c_path], capture_output=True, text=True, check=True
    ).stdout
    with open(py_path, "w") as f:
        f.write(py_code)
    py_out = subprocess.run(
        [sys.executable, py_path], capture_output=True, text=True, check=True
    ).stdout.splitlines()

    assert len(gcc_out) == len(py_out), f"{name}: line count mismatch"
    mismatches = []
    for gl, pl in zip(gcc_out, py_out):
        if gl != pl:
            mismatches.append((gl, pl))
    if mismatches:
        # Pinpoint exact failing expression in first failing chunk
        c0 = int(mismatches[0][0].split()[0])
        vi = int(mismatches[0][0].split()[1])
        a, b, c, d = VECS[vi]
        for idx in range(c0, min(c0 + chunk, n)):
            e = expr_list[idx]
            mini_c = (
                f"#include <stdio.h>\nint main(){{ int a={clit(a)},b={clit(b)},c={clit(c)},d={clit(d)}; "
                f'printf("%d\\n", ({e})); return 0; }}\n'
            )
            mc = os.path.join(tmp, "mini.c")
            mb = os.path.join(tmp, "mini_gcc")
            mp = os.path.join(tmp, "mini.py")
            with open(mc, "w") as f:
                f.write(mini_c)
            subprocess.run(["gcc", "-O1", mc, "-o", mb], check=True)
            go = subprocess.run([mb], capture_output=True, text=True, check=True).stdout.strip()
            pc = subprocess.run([sys.executable, OTCC, mc], capture_output=True, text=True, check=True).stdout
            with open(mp, "w") as f:
                f.write(pc)
            po = subprocess.run([sys.executable, mp], capture_output=True, text=True, check=True).stdout.strip()
            if go != po:
                raise AssertionError(
                    f"MISMATCH in {name} expr #{idx} ({e}) at vec={VECS[vi]}: gcc={go} vs py={po}"
                )
        raise AssertionError(f"MISMATCH in {name}: {mismatches[:3]}")
    return n


def main():
    rng = random.Random(20261206)
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        total += run_batch(tmp, "adv", ADVERSARIAL)
        for b in range(3):
            exprs = [gen_expr(rng, rng.randint(3, 5))[0] for _ in range(1000)]
            total += run_batch(tmp, f"fuzz{b}", exprs)
    print(f"expr_fuzz: {total} expressions ({total * len(VECS)} evaluations) == gcc UBSan, 0 mismatches")


if __name__ == "__main__":
    main()
