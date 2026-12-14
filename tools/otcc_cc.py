#!/usr/bin/env python3
"""TCC-compatible compiler/linker/runner driver for otcc_py + PyELF.

Supports standard tcc/gcc flags:
  -S                 Compile .c -> readable Python source (.py, or stdout with -o -)
  -c                 Compile .c -> PYELF1 relocatable object (.o, ET_REL)
  -shared            Build PYELF1 shared library (.so, ET_DYN) from .c or .o
  -o FILE            Output file (.o, .so, .py standalone, or PYELF1 executable)
  -I DIR             Include search directory
  -L DIR             Library search directory (for -lNAME)
  -l NAME            Link against lib<NAME>.so (dynamic DT_NEEDED) or lib<NAME>.a / <NAME>.o
  -D MACRO[=VAL]     Define preprocessor macro
  -U MACRO           Undefine preprocessor macro
  -Wl,-rpath,DIR     Add runtime library search path (DT_RPATH)
  -run               Compile, link in memory, and execute immediately (args after -- or file)
  -fsanitize=address / --asan, --trap, -z (compress PYELF1Z)
  -fPIC, -O*, -Wall, -Wextra, -w (accepted for tcc/gcc compatibility)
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

sys.path.insert(0, str(TOOLS_DIR))
import pyelf  # noqa: E402


def _run_otcc(args: list[str], stdin_bytes: bytes | None = None) -> str:
    r = subprocess.run([sys.executable, str(OTCC)] + args, input=stdin_bytes, capture_output=True)
    if r.returncode != 0:
        err = r.stderr.decode("utf-8", "replace")
        raise SystemExit(f"otcc_cc: compilation failed:\n{err}")
    return r.stdout.decode("utf-8")


def _compile_c_to_obj(
    c_path: Path,
    *,
    otcc_flags: list[str],
    shared: bool = False,
    soname: str | None = None,
    mod_name: str | None = None,
) -> dict[str, Any]:
    name = mod_name or c_path.stem
    args = ["--obj", "--src", str(c_path)] + otcc_flags
    py_src = _run_otcc(args, stdin_bytes=c_path.read_bytes())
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


def _resolve_lib(name: str, lib_dirs: list[Path], *, static: bool) -> tuple[str, Path]:
    """Find lib<name>.so or <name>.o in -L dirs."""
    search = lib_dirs + [Path.cwd()]
    order = [f"lib{name}.a", f"{name}.o", f"lib{name}.so"] if static else [f"lib{name}.so", f"lib{name}.a", f"{name}.o"]
    for d in search:
        for fname in order:
            p = d / fname
            if p.is_file():
                kind = "shared" if fname.endswith(".so") else "object"
                return kind, p
    raise SystemExit(f"otcc_cc: cannot find -l{name} in {[str(d) for d in search]}")


def main(argv: list[str] | None = None) -> int:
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
                else:
                    j += 1
            i += 1
        elif a in ("-fsanitize=address", "--asan"):
            asan = True; i += 1
        elif a in ("--trap", "-ftrapv"):
            trap = True; i += 1
        elif a == "--use-libpy":
            use_libpy = True; i += 1
        elif a in ("-fPIC", "-fpic", "-Wall", "-Wextra", "-w", "-g") or a.startswith("-O") or a.startswith("-std="):
            i += 1
        elif a == "-":
            inputs.append(Path("-")); i += 1
        elif a.startswith("-"):
            raise SystemExit(f"otcc_cc: unknown option '{a}'")
        else:
            inputs.append(Path(a)); i += 1

    if not inputs:
        raise SystemExit("otcc_cc: no input files")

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

    # Mode 0: -S (emit readable Python "assembly")
    if emit_asm:
        if len(inputs) > 1 and out_path is not None:
            raise SystemExit("otcc_cc: cannot specify -o with -S and multiple files")
        for inp in inputs:
            if str(inp) == "-":
                c_bytes = sys.stdin.buffer.read()
                src_args = ["--obj"]
                default_dst = Path("-")
            else:
                c_bytes = inp.read_bytes()
                src_args = ["--obj", "--src", str(inp)]
                default_dst = inp.with_suffix(".py")
            py_src = _run_otcc(src_args + otcc_flags, stdin_bytes=c_bytes)
            dst = out_path or default_dst
            if str(dst) == "-":
                sys.stdout.write(py_src)
            else:
                dst.write_text(py_src, encoding="utf-8")
        return 0

    # Mode 1: -c (compile only -> .o ET_REL)
    if compile_only:
        if len(inputs) > 1 and out_path is not None:
            raise SystemExit("otcc_cc: cannot specify -o with -c and multiple files")
        for inp in inputs:
            dst = out_path or inp.with_suffix(".o")
            obj = _compile_c_to_obj(inp, otcc_flags=otcc_flags, shared=False)
            pyelf.save_pyelf(obj, dst, compress=compress)
        return 0

    # Mode 2: -shared (build .so ET_DYN from .c or .o)
    if shared:
        if len(inputs) != 1:
            raise SystemExit("otcc_cc: -shared currently expects 1 input (.c or .o)")
        inp = inputs[0]
        dst = out_path or Path(f"lib{inp.stem}.so")
        sn = soname or dst.name
        mod_name = inp.stem
        if mod_name.startswith("lib"):
            mod_name = mod_name[3:]
        if inp.suffix == ".c":
            sh_obj = _compile_c_to_obj(inp, otcc_flags=otcc_flags, shared=True, soname=sn, mod_name=mod_name)
        else:
            sh_obj = pyelf.object_to_shared(pyelf.load_pyelf(inp), soname=sn)
        pyelf.save_pyelf(sh_obj, dst, compress=compress)
        return 0

    # Mode 3: Link (and optionally -run in memory)
    static_objs: list[dict[str, Any]] = []
    shared_objs: list[dict[str, Any]] = []
    extra_lib_dirs: list[Path] = list(lib_dirs)

    for inp in inputs:
        if inp.suffix == ".c":
            static_objs.append(_compile_c_to_obj(inp, otcc_flags=otcc_flags, shared=False))
        else:
            loaded = pyelf.load_pyelf(inp)
            if loaded.get("kind") == "shared":
                shared_objs.append(loaded)
                extra_lib_dirs.append(inp.resolve().parent)
            else:
                static_objs.append(loaded)

    for lname in libs:
        lkind, lpath = _resolve_lib(lname, lib_dirs, static=static)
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
            raise SystemExit("otcc_cc: cannot emit standalone .py when dynamically linked with .so; use -o <app> (PyELF) or -static")
        dst.write_text(standalone_py, encoding="utf-8")
    else:
        pyelf.save_pyelf(exe_obj, dst, compress=compress)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
