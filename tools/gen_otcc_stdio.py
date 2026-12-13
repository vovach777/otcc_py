#!/usr/bin/env python3
"""Generate C emission code for otcc_py.c from crt/stdio.py (single source of truth).

Usage:
    python3 tools/gen_otcc_stdio.py <path/to/crt/stdio.py> <path/to/otcc_py.c>

Extracts the pure printf formatter core from crt/stdio.py, rewrites Python
builtins/stdlib references to otcc_py's underscore-prefixed runtime aliases
(so user C variables can never shadow them), and updates the generated block
between:
    /* === BEGIN GENERATED CRT/STDIO === */
    /* === END GENERATED CRT/STDIO === */
in otcc_py.c.
"""

import ast
import sys
from pathlib import Path

BEGIN_MARKER = "/* === BEGIN GENERATED CRT/STDIO === */"
END_MARKER = "/* === END GENERATED CRT/STDIO === */"

KEEP_DEFS = {
    "_FMT_CACHE_MAX",
    "_FMT_CACHE",
    "_S_F64_PACK",
    "_S_U64_UNPACK",
    "_default_on_error",
    "_hex_round_up",
    "_hex_float",
    "_pad_raw",
    "_pad_num_parts",
    "parse_fmt",
    "format_parsed",
    "format_c",
}

RENAME_TOP = {
    "_FMT_CACHE_MAX": "_CRT_FMT_CACHE_MAX",
    "_FMT_CACHE": "_CRT_FMT_CACHE",
    "_S_F64_PACK": "_CRT_S_F64_PACK",
    "_S_U64_UNPACK": "_CRT_S_U64_UNPACK",
    "_default_on_error": "_crt_on_error",
    "_hex_round_up": "_crt_hex_round_up",
    "_hex_float": "_crt_hex_float",
    "_pad_raw": "_crt_pad_raw",
    "_pad_num_parts": "_crt_pad_num_parts",
    "parse_fmt": "_crt_parse_fmt",
    "format_parsed": "_crt_format_parsed",
    "format_c": "_crt_format_c",
}

BUILTIN_ALIASES = {
    "len": "_len",
    "int": "_int",
    "float": "_float_t",
    "str": "_str_t",
    "bytes": "_bytes",
    "bytearray": "_bytearray",
    "isinstance": "_isinstance",
    "format": "_format",
    "chr": "_chr",
    "any": "_any",
    "tuple": "_tuple",
    "RuntimeError": "_RuntimeError",
    "math": "_math",
    "struct": "_struct",
}


def _drop_docstring(body):
    if (
        body
        and isinstance(body[0], ast.Expr)
        and isinstance(body[0].value, ast.Constant)
        and isinstance(body[0].value.value, str)
    ):
        return body[1:]
    return body


class _Rewriter(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        if node.name in RENAME_TOP:
            node.name = RENAME_TOP[node.name]
        node.body = _drop_docstring(node.body)
        self.generic_visit(node)
        return node

    def visit_Name(self, node):
        if node.id in RENAME_TOP:
            node.id = RENAME_TOP[node.id]
        elif isinstance(node.ctx, ast.Load) and node.id in BUILTIN_ALIASES:
            node.id = BUILTIN_ALIASES[node.id]
        return node


def extract_stdio_py(stdio_path: Path) -> list[str]:
    tree = ast.parse(stdio_path.read_text(encoding="utf-8"))
    kept = []
    for st in tree.body:
        if isinstance(st, ast.FunctionDef) and st.name in KEEP_DEFS:
            kept.append(st)
        elif isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            if st.targets[0].id in KEEP_DEFS:
                kept.append(st)
    mod = ast.Module(body=kept, type_ignores=[])
    _Rewriter().visit(mod)
    ast.fix_missing_locations(mod)
    text = ast.unparse(mod)
    lines = [ln for ln in text.splitlines() if ln.strip()]
    # Add otcc_py adapter glue
    lines.append("def _cstr_b(p):")
    lines.append("    return p if _isinstance(p, _bytes) else _cstr(p).encode('latin1')")
    lines.append("def _fmt_c(fmt, args):")
    lines.append("    return _crt_format_c(fmt, args, _cstr_b)")
    return lines


def escape_c_printf_line(py_line: str) -> str:
    out = []
    for ch in py_line:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "%":
            out.append("%%")
        else:
            out.append(ch)
    return "".join(out)


def render_c_function(py_lines: list[str]) -> str:
    out = [
        BEGIN_MARKER,
        "/* Auto-generated from crt/stdio.py by tools/gen_otcc_stdio.py -- do not hand-edit. */",
        "void emit_crt_stdio_fmt() {",
    ]
    for ln in py_lines:
        out.append(f'    printf("{escape_c_printf_line(ln)}\\n");')
    out.append("}")
    out.append(END_MARKER)
    return "\n".join(out)


def main():
    if len(sys.argv) != 3:
        sys.stderr.write("usage: gen_otcc_stdio.py <crt/stdio.py> <otcc_py.c>\n")
        return 2
    stdio_path = Path(sys.argv[1])
    otcc_path = Path(sys.argv[2])
    py_lines = extract_stdio_py(stdio_path)
    c_block = render_c_function(py_lines)

    src = otcc_path.read_text(encoding="utf-8")
    if BEGIN_MARKER in src and END_MARKER in src:
        i0 = src.index(BEGIN_MARKER)
        i1 = src.index(END_MARKER) + len(END_MARKER)
        src = src[:i0] + c_block + src[i1:]
    else:
        anchor = "void emit_runtime() {"
        assert anchor in src, "emit_runtime() not found"
        src = src.replace(anchor, c_block + "\n\n" + anchor, 1)
    otcc_path.write_text(src, encoding="utf-8")
    print(f"Generated emit_crt_stdio_fmt() ({len(py_lines)} Python lines) into {otcc_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
