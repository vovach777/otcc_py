#!/usr/bin/env python3
"""PyELF — version-independent object/archive format (.pyelf) & executor for otcc_py.

Format PYELF1 (JSON or zlib-compressed PYELF1Z):
  - kind="archive": runtime archive (`otcc_rt.pyelf`, analog of libc.a / crt0.o)
  - kind="object" : compiled C module (`rc5ref.pyelf`, analog of rc5ref.o)
  - kind="exec"   : linked executable (`rc5_test.pyelf`, ready for `pyelf exec`)

Subcommands:
  pack-rt   <otcc_rt.py>  -o <otcc_rt.pyelf>  [-z]
  pack-mod  <mod.py>      -o <mod.pyelf>      [--name NAME] [-z]
  info      <file.pyelf>
  link      --rt <otcc_rt.pyelf> [--mod <m.pyelf> ...] --main <main.py>
            (-o <standalone.py> | --exec-out <app.pyelf> [-z])
  exec      <app.pyelf> [-- args...]
  exec      --rt <otcc_rt.pyelf> [--mod <m.pyelf> ...] <main.py> [-- args...]
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
import types
import zlib
from pathlib import Path
from typing import Any

MAGIC = "PYELF1"
ZLIB_HEADER = b"PYELF1Z\n"
ABI_VERSION = 1

_VIEW_NAMES = frozenset({"_Vb", "_VB", "_Vh", "_VH", "_Vi", "_VI", "_Vq", "_VQ", "_Vf", "_Vd"})


def _names_in_node(node: ast.AST) -> set[str]:
    out: set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name):
            out.add(sub.id)
    return out


def _assign_targets(stmt: ast.AST) -> list[str]:
    names: list[str] = []
    if isinstance(stmt, ast.Assign):
        for t in stmt.targets:
            if isinstance(t, ast.Name):
                names.append(t.id)
            elif isinstance(t, (ast.Tuple, ast.List)):
                for elt in t.elts:
                    if isinstance(elt, ast.Name):
                        names.append(elt.id)
    elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
        names.append(stmt.target.id)
    return names


def _collect_try_targets(stmt: ast.Try) -> list[str]:
    names: list[str] = []
    for block in (stmt.body, *(h.body for h in stmt.handlers), stmt.orelse, stmt.finalbody):
        for s in block:
            for n in _assign_targets(s):
                if n not in names:
                    names.append(n)
    return names


def _parse_granules(
    mod_name: str,
    source: str,
    *,
    is_rt: bool = False,
) -> tuple[list[dict[str, Any]], list[str], list[str]]:
    """Decompose an otcc_rt.py or otcc --mod .py file into atomic PYELF1 granules."""
    tree = ast.parse(source)
    imports: dict[str, str] = {}
    body_stmts: list[ast.stmt] = []
    exports: list[str] = []
    init_ids: list[str] = []

    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom):
            if stmt.module == "otcc_rt":
                continue
            mod = stmt.module or ""
            for a in stmt.names:
                local = a.asname or a.name
                code = f"from {mod} import {a.name} as {a.asname}" if a.asname else f"from {mod} import {a.name}"
                imports[local] = code
        elif isinstance(stmt, ast.Import):
            for a in stmt.names:
                local = a.asname or a.name.split(".")[0]
                code = f"import {a.name} as {a.asname}" if a.asname else f"import {a.name}"
                imports[local] = code
        elif not is_rt and isinstance(stmt, ast.If):
            # Drop module-level ASAN mismatch guard (handled at link/load time)
            src_if = ast.unparse(stmt)
            if "_ASAN" in src_if and "otcc_rt.py ASan mode mismatch" in src_if:
                continue
            body_stmts.append(stmt)
        else:
            # Capture _EXPORTS = _frozenset([...]) in --mod files
            if not is_rt and isinstance(stmt, ast.Assign):
                tgts = _assign_targets(stmt)
                if tgts == ["_EXPORTS"] and isinstance(stmt.value, ast.Call):
                    if stmt.value.args and isinstance(stmt.value.args[0], (ast.List, ast.Tuple, ast.Set)):
                        for elt in stmt.value.args[0].elts:
                            if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                exports.append(elt.value)
                    continue
                if tgts in (["__all__"], ["_LMAP"], ["_CFILE"], ["_LBASE"]):
                    continue
            if is_rt and isinstance(stmt, ast.Assign) and _assign_targets(stmt) == ["__all__"]:
                continue
            body_stmts.append(stmt)

    # First pass: index local symbols -> granule id
    sym_to_id: dict[str, str] = {}
    stmt_meta: list[tuple[ast.stmt, str, str, list[str]]] = []
    anon_idx = 0

    for stmt in body_stmts:
        if isinstance(stmt, ast.FunctionDef):
            gid = f"{mod_name}:{stmt.name}"
            sym_to_id[stmt.name] = gid
            stmt_meta.append((stmt, gid, "func", [stmt.name]))
        elif isinstance(stmt, (ast.Assign, ast.AnnAssign)):
            tgts = _assign_targets(stmt)
            if not tgts:
                anon_idx += 1
                gid = f"{mod_name}:__init_{anon_idx}"
                stmt_meta.append((stmt, gid, "init", []))
            else:
                gid = f"{mod_name}:{tgts[0]}"
                for t in tgts:
                    sym_to_id[t] = gid
                stmt_meta.append((stmt, gid, "const", tgts))
        elif isinstance(stmt, ast.Try):
            tgts = _collect_try_targets(stmt)
            if tgts:
                gid = f"{mod_name}:{tgts[0]}"
                for t in tgts:
                    sym_to_id[t] = gid
                stmt_meta.append((stmt, gid, "const", tgts))
            else:
                anon_idx += 1
                gid = f"{mod_name}:__init_{anon_idx}"
                stmt_meta.append((stmt, gid, "init", []))
        elif isinstance(stmt, ast.Expr):
            code = ast.unparse(stmt)
            if is_rt and code == "_build_views()":
                gid = f"{mod_name}:__init_views"
            else:
                anon_idx += 1
                gid = f"{mod_name}:__init_{anon_idx}"
                init_ids.append(gid)
            stmt_meta.append((stmt, gid, "init", []))
        else:
            anon_idx += 1
            gid = f"{mod_name}:__init_{anon_idx}"
            init_ids.append(gid)
            stmt_meta.append((stmt, gid, "init", []))

    has_init_views = is_rt and any(gid == f"{mod_name}:__init_views" for _, gid, _, _ in stmt_meta)

    # Second pass: compute deps and imports for each granule
    sections: list[dict[str, Any]] = []
    for stmt, gid, kind, provides in stmt_meta:
        if isinstance(stmt, ast.Assign):
            used = _names_in_node(stmt.value)
        elif isinstance(stmt, ast.AnnAssign):
            used = _names_in_node(stmt.value) if stmt.value is not None else set()
        else:
            used = _names_in_node(stmt)

        deps: set[str] = set()
        imps: set[str] = set()
        ext_refs: set[str] = set()
        excl = set(provides)

        for n in used:
            if n in excl:
                continue
            if n in sym_to_id:
                deps.add(sym_to_id[n])
            elif n in imports:
                imps.add(imports[n])
            elif not is_rt:
                ext_refs.add(n)

        # In otcc_rt, any granule using a typed view (_Vi, _VI, ...) depends on __init_views
        if has_init_views and gid != f"{mod_name}:__init_views":
            if (used & _VIEW_NAMES) and not (set(provides) & _VIEW_NAMES) and gid != f"{mod_name}:_build_views":
                deps.add(f"{mod_name}:__init_views")

        sec: dict[str, Any] = {
            "id": gid,
            "module": mod_name,
            "name": provides[0] if provides else gid.split(":", 1)[1],
            "provides": provides,
            "kind": kind,
            "deps": sorted(deps),
            "imports": sorted(imps),
            "body": ast.unparse(stmt),
        }
        if not is_rt and ext_refs:
            sec["rt_refs"] = sorted(ext_refs)
        sections.append(sec)

    if is_rt:
        exports = sorted(sym_to_id.keys())

    return sections, exports, init_ids


def pack_rt(rt_path: Path) -> dict[str, Any]:
    src = rt_path.read_text(encoding="utf-8")
    sections, exports, init_ids = _parse_granules("rt", src, is_rt=True)
    h = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16]
    return {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "archive",
        "name": "otcc_rt",
        "min_python": "3.8",
        "sha256": h,
        "exports": {sym: f"rt:{sym}" for sym in exports},
        "init": init_ids,
        "sections": sections,
        "entry": None,
    }


def pack_mod(mod_path: Path, name: str | None = None) -> dict[str, Any]:
    mod_name = name or mod_path.stem
    src = mod_path.read_text(encoding="utf-8")
    sections, exports, init_ids = _parse_granules(mod_name, src, is_rt=False)
    h = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16]
    return {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "object",
        "name": mod_name,
        "min_python": "3.8",
        "sha256": h,
        "exports": {sym: f"{mod_name}:{sym}" for sym in exports},
        "init": init_ids,
        "sections": sections,
        "entry": None,
    }


def save_pyelf(obj: dict[str, Any], path: Path, *, compress: bool = False) -> int:
    raw = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    data = (ZLIB_HEADER + zlib.compress(raw, 9)) if compress else raw
    path.write_bytes(data)
    return len(data)


def load_pyelf(path: Path) -> dict[str, Any]:
    data = path.read_bytes()
    raw = zlib.decompress(data[len(ZLIB_HEADER):]) if data.startswith(ZLIB_HEADER) else data
    obj = json.loads(raw.decode("utf-8"))
    if obj.get("magic") != MAGIC or obj.get("abi") != ABI_VERSION:
        raise ValueError(f"Unsupported PyELF: magic={obj.get('magic')} abi={obj.get('abi')}")
    return obj


def _strip_main_boilerplate(main_src: str, mod_names: set[str]) -> tuple[str, list[tuple[str, str]], list[str]]:
    """Strip `from otcc_rt import *`, `import <mod>`, and `X = _link(mod, 'X', ...)` from main.py.

    Returns (cleaned_main_src, [(mod_name, sym_name), ...], extra_imports).
    """
    tree = ast.parse(main_src)
    linked_syms: list[tuple[str, str]] = []
    extra_imports: list[str] = []
    kept: list[ast.stmt] = []

    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom) and stmt.module == "otcc_rt":
            continue
        if isinstance(stmt, ast.Import):
            rem = []
            for a in stmt.names:
                if a.name in mod_names:
                    continue
                rem.append(a)
            if rem:
                extra_imports.append(ast.unparse(ast.Import(names=rem)))
            continue
        if isinstance(stmt, ast.If):
            s = ast.unparse(stmt)
            if "_ASAN" in s and "otcc_rt.py ASan mode mismatch" in s:
                continue
        if isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Call):
            fn = stmt.value.func
            if isinstance(fn, ast.Name) and fn.id == "_link" and len(stmt.value.args) >= 2:
                a0, a1 = stmt.value.args[0], stmt.value.args[1]
                if isinstance(a0, ast.Name) and a0.id in mod_names and isinstance(a1, ast.Constant) and isinstance(a1.value, str):
                    linked_syms.append((a0.id, a1.value))
                    continue
        kept.append(stmt)

    cleaned = "\n".join(ast.unparse(s) for s in kept) + "\n"
    return cleaned, linked_syms, extra_imports


def link_executable(
    rt_arch: dict[str, Any],
    mod_objs: list[dict[str, Any]],
    main_src: str,
) -> tuple[dict[str, Any], str, dict[str, int]]:
    """Static linker (--gc-sections): link otcc_rt + object modules + main into flat crt0 + PYELF1 exec."""
    mods_by_name = {m["name"]: m for m in mod_objs}
    cleaned_main, linked_syms, extra_imports = _strip_main_boilerplate(main_src, set(mods_by_name))
    main_names = _names_in_node(ast.parse(cleaned_main))

    # 1. Resolve needed granules in each object module (gc-sections: only actually referenced symbols!)
    selected_mod_secs: list[dict[str, Any]] = []
    rt_roots: set[str] = set()
    mod_stats: dict[str, int] = {}

    for mname, mobj in mods_by_name.items():
        by_id = {s["id"]: s for s in mobj["sections"]}
        needed: set[str] = set(mobj.get("init", ()))
        queue: list[str] = list(needed)
        for lm, sym in linked_syms:
            if lm == mname and sym in main_names:
                gid = mobj["exports"].get(sym)
                if gid is None or gid not in by_id:
                    raise KeyError(f"Unresolved symbol '{sym}' in module '{mname}'")
                if gid not in needed:
                    needed.add(gid)
                    queue.append(gid)
        while queue:
            cur = queue.pop()
            for dep in by_id[cur].get("deps", ()):
                if dep in by_id and dep not in needed:
                    needed.add(dep)
                    queue.append(dep)
        kept = [s for s in mobj["sections"] if s["id"] in needed]
        selected_mod_secs.extend(kept)
        mod_stats[f"{mname}_kept"] = len(kept)
        mod_stats[f"{mname}_total"] = len(mobj["sections"])
        for s in kept:
            rt_roots.update(s.get("rt_refs", ()))

    # 2. Scan cleaned_main for references to rt symbols
    rt_by_id = {s["id"]: s for s in rt_arch["sections"]}
    rt_sym_map: dict[str, str] = {}
    for s in rt_arch["sections"]:
        for p in s.get("provides", ()):
            rt_sym_map[p] = s["id"]

    rt_needed: set[str] = set(rt_arch.get("init", ()))
    for n in main_names | rt_roots:
        if n in rt_sym_map:
            rt_needed.add(rt_sym_map[n])
    # If any typed view is referenced directly in main or modules, pull __init_views
    if ((main_names | rt_roots) & _VIEW_NAMES) and "rt:__init_views" in rt_by_id:
        rt_needed.add("rt:__init_views")

    # Transitive closure inside otcc_rt
    queue = list(rt_needed)
    while queue:
        cur = queue.pop()
        for dep in rt_by_id[cur].get("deps", ()):
            if dep in rt_by_id and dep not in rt_needed:
                rt_needed.add(dep)
                queue.append(dep)

    selected_rt_secs = [s for s in rt_arch["sections"] if s["id"] in rt_needed]
    mod_stats["rt_kept"] = len(selected_rt_secs)
    mod_stats["rt_total"] = len(rt_arch["sections"])

    # 3. Assemble flat standalone Python (crt0 + modules + main)
    all_secs = selected_rt_secs + selected_mod_secs
    imports: list[str] = []
    seen_imp: set[str] = set()
    for imp in extra_imports:
        if imp not in seen_imp:
            seen_imp.add(imp); imports.append(imp)
    for s in all_secs:
        for imp in s.get("imports", ()):
            if imp not in seen_imp:
                seen_imp.add(imp); imports.append(imp)

    parts: list[str] = []
    if imports:
        parts.append("\n".join(imports))
    for s in all_secs:
        parts.append(s["body"])
    parts.append(cleaned_main)
    standalone_py = "\n".join(parts)

    exe_obj = {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "exec",
        "name": "a.pyelf",
        "min_python": rt_arch.get("min_python", "3.8"),
        "sha256": hashlib.sha256(standalone_py.encode("utf-8")).hexdigest()[:16],
        "exports": {},
        "init": [],
        "sections": all_secs,
        "extra_imports": extra_imports,
        "entry": {"name": "__main__", "code": cleaned_main},
    }
    return exe_obj, standalone_py, mod_stats


def _render_module_from_pyelf(obj: dict[str, Any], *, import_rt: bool = False) -> str:
    imports: list[str] = []
    seen: set[str] = set()
    for s in obj["sections"]:
        for imp in s.get("imports", ()):
            if imp not in seen:
                seen.add(imp); imports.append(imp)
    parts: list[str] = []
    if imports:
        parts.append("\n".join(imports))
    if import_rt:
        parts.append("from otcc_rt import *")
    for s in obj["sections"]:
        parts.append(s["body"])
    if obj.get("kind") == "archive":
        exps = sorted(obj.get("exports", {}).keys())
        parts.append(f"__all__ = {exps!r}")
    elif obj.get("kind") == "object":
        exps = sorted(obj.get("exports", {}).keys())
        parts.append(f"_EXPORTS = frozenset({exps!r})")
    return "\n".join(parts) + "\n"


def mount_pyelf_modules(rt_path: Path, mod_paths: list[Path]) -> None:
    """Dynamic ELF loader: mount otcc_rt.pyelf and object .pyelf modules into sys.modules."""
    rt_obj = load_pyelf(rt_path)
    rt_mod = types.ModuleType("otcc_rt")
    rt_mod.__file__ = f"<pyelf:{rt_path.name}>"
    rt_src = _render_module_from_pyelf(rt_obj, import_rt=False)
    exec(compile(rt_src, rt_mod.__file__, "exec"), rt_mod.__dict__)
    sys.modules["otcc_rt"] = rt_mod

    for mp in mod_paths:
        mobj = load_pyelf(mp)
        mname = mobj["name"]
        mod = types.ModuleType(mname)
        mod.__file__ = f"<pyelf:{mp.name}>"
        msrc = _render_module_from_pyelf(mobj, import_rt=True)
        exec(compile(msrc, mod.__file__, "exec"), mod.__dict__)
        sys.modules[mname] = mod


def exec_pyelf(path: Path, argv: list[str]) -> int:
    """Execute a `kind="exec"` PyELF file directly in memory."""
    obj = load_pyelf(path)
    if obj.get("kind") != "exec" or not obj.get("entry"):
        raise ValueError(f"{path} is not a PyELF executable (kind={obj.get('kind')})")
    imports: list[str] = []
    seen: set[str] = set()
    for imp in obj.get("extra_imports", ()):
        if imp not in seen:
            seen.add(imp); imports.append(imp)
    for s in obj["sections"]:
        for imp in s.get("imports", ()):
            if imp not in seen:
                seen.add(imp); imports.append(imp)
    parts: list[str] = []
    if imports:
        parts.append("\n".join(imports))
    for s in obj["sections"]:
        parts.append(s["body"])
    parts.append(obj["entry"]["code"])
    full_src = "\n".join(parts)

    ns: dict[str, Any] = {"__name__": "__main__", "__file__": f"<pyelf:{path.name}>"}
    old_argv = sys.argv
    sys.argv = [str(path)] + argv
    try:
        try:
            exec(compile(full_src, ns["__file__"], "exec"), ns)
            return 0
        except SystemExit as e:
            return int(e.code) if isinstance(e.code, int) else (0 if e.code is None else 1)
    finally:
        sys.argv = old_argv


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(__doc__.strip())
        return 0
    cmd, rest = args[0], args[1:]

    if cmd == "pack-rt":
        src = Path(rest[0]); out = Path("otcc_rt.pyelf"); comp = False
        i = 1
        while i < len(rest):
            if rest[i] == "-o": out = Path(rest[i + 1]); i += 2
            elif rest[i] == "-z": comp = True; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        obj = pack_rt(src)
        n = save_pyelf(obj, out, compress=comp)
        print(f"packed rt {len(obj['sections'])} granules -> {out} ({n} B, sha256={obj['sha256']})")
        return 0

    if cmd == "pack-mod":
        src = Path(rest[0]); out = src.with_suffix(".pyelf"); comp = False; name = None
        i = 1
        while i < len(rest):
            if rest[i] == "-o": out = Path(rest[i + 1]); i += 2
            elif rest[i] == "--name": name = rest[i + 1]; i += 2
            elif rest[i] == "-z": comp = True; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        obj = pack_mod(src, name=name)
        n = save_pyelf(obj, out, compress=comp)
        print(f"packed mod '{obj['name']}' {len(obj['sections'])} granules (exports={sorted(obj['exports'])}) -> {out} ({n} B)")
        return 0

    if cmd == "info":
        obj = load_pyelf(Path(rest[0]))
        print(f"PYELF1 abi={obj['abi']} kind={obj['kind']} name={obj.get('name')} sha256={obj['sha256']} sections={len(obj['sections'])}")
        if obj.get("exports"):
            print("exports:", ", ".join(sorted(obj["exports"].keys())[:20]),
                  "..." if len(obj["exports"]) > 20 else "")
        return 0

    if cmd == "link":
        rt_p: Path | None = None; mod_ps: list[Path] = []; main_p: Path | None = None
        out_py: Path | None = None; out_exec: Path | None = None; comp = False
        i = 0
        while i < len(rest):
            if rest[i] == "--rt": rt_p = Path(rest[i + 1]); i += 2
            elif rest[i] == "--mod": mod_ps.append(Path(rest[i + 1])); i += 2
            elif rest[i] == "--main": main_p = Path(rest[i + 1]); i += 2
            elif rest[i] == "-o": out_py = Path(rest[i + 1]); i += 2
            elif rest[i] == "--exec-out": out_exec = Path(rest[i + 1]); i += 2
            elif rest[i] == "-z": comp = True; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        if rt_p is None or main_p is None:
            raise SystemExit("link requires --rt and --main")
        exe_obj, standalone_py, stats = link_executable(
            load_pyelf(rt_p), [load_pyelf(p) for p in mod_ps], main_p.read_text(encoding="utf-8")
        )
        if out_exec is not None:
            n = save_pyelf(exe_obj, out_exec, compress=comp)
            print(f"linked -> {out_exec} ({n} B) stats={stats}")
        elif out_py is not None:
            out_py.write_text(standalone_py, encoding="utf-8")
            print(f"linked -> {out_py} ({len(standalone_py)} B) stats={stats}")
        else:
            sys.stdout.write(standalone_py)
        return 0

    if cmd == "exec":
        if rest and rest[0] == "--rt":
            rt_p: Path | None = None; mod_ps: list[Path] = []
            i = 0
            while i < len(rest):
                if rest[i] == "--rt": rt_p = Path(rest[i + 1]); i += 2
                elif rest[i] == "--mod": mod_ps.append(Path(rest[i + 1])); i += 2
                else: break
            script = Path(rest[i]); s_args = rest[i + 1:]
            if s_args and s_args[0] == "--": s_args = s_args[1:]
            assert rt_p is not None
            mount_pyelf_modules(rt_p, mod_ps)
            ns: dict[str, Any] = {"__name__": "__main__", "__file__": str(script)}
            old_argv = sys.argv
            sys.argv = [str(script)] + s_args
            try:
                try:
                    exec(compile(script.read_text(encoding="utf-8"), str(script), "exec"), ns)
                    return 0
                except SystemExit as e:
                    return int(e.code) if isinstance(e.code, int) else (0 if e.code is None else 1)
            finally:
                sys.argv = old_argv
        else:
            exe_p = Path(rest[0]); s_args = rest[1:]
            if s_args and s_args[0] == "--": s_args = s_args[1:]
            return exec_pyelf(exe_p, s_args)

    raise SystemExit(f"unknown command: {cmd}")


if __name__ == "__main__":
    raise SystemExit(main())
