#!/usr/bin/env python3
"""PyELF — version-independent ELF-like object/shared/archive/exec format (.pyelf) & loader for otcc_py.

Format PYELF1 (JSON or zlib-compressed PYELF1Z):
  - kind="archive": runtime archive (`otcc_rt.pyelf`, analog of libc.a / crt0.o)
  - kind="object" : relocatable object (`rc5ref.o`, analog of ELF ET_REL)
  - kind="shared" : shared library (`librc5ref.so`, analog of ELF ET_DYN)
  - kind="exec"   : executable (`rc5_app`, analog of ELF ET_EXEC; supports DT_NEEDED + DT_RPATH)

Subcommands:
  pack-rt   <otcc_rt.py>  -o <otcc_rt.pyelf>  [-z]
  pack-mod  <mod.py>      -o <mod.o>          [--name NAME] [--shared --soname libX.so] [-z]
  info      <file>
  link      --rt <otcc_rt.pyelf> [--obj <a.o> ...] [--shared <libX.so> ...] [--rpath DIR ...]
            (--main <main.py> | --entry main) (-o <standalone.py> | --exec-out <app> [-z])
  exec      <app> [-- args...]
  exec      --rt <otcc_rt.pyelf> [--mod <m.o> ...] <main.py> [-- args...]
"""

from __future__ import annotations

import ast
import base64
import hashlib
import json
import os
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
) -> tuple[list[dict[str, Any]], list[str], list[str], list[dict[str, str]], int | None]:
    """Decompose an otcc_rt.py or otcc --mod .py file into atomic PYELF1 granules.

    Returns (sections, exports, init_ids, ext_links, main_arity).
    """
    tree = ast.parse(source)
    imports: dict[str, str] = {}
    body_stmts: list[ast.stmt] = []
    exports: list[str] = []
    init_ids: list[str] = []
    ext_links: list[dict[str, str]] = []
    linked_mod_names: set[str] = set()
    main_arity: int | None = None

    # Pre-scan for `X = _link(mod, 'X', ...)` to know which `import mod` are external C modules
    for stmt in tree.body:
        if isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Call):
            fn = stmt.value.func
            if isinstance(fn, ast.Name) and fn.id == "_link" and len(stmt.value.args) >= 2:
                a0, a1 = stmt.value.args[0], stmt.value.args[1]
                if isinstance(a0, ast.Name) and isinstance(a1, ast.Constant) and isinstance(a1.value, str):
                    linked_mod_names.add(a0.id)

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
                if a.name in linked_mod_names:
                    continue
                local = a.asname or a.name.split(".")[0]
                code = f"import {a.name} as {a.asname}" if a.asname else f"import {a.name}"
                imports[local] = code
        elif not is_rt and isinstance(stmt, ast.If):
            src_if = ast.unparse(stmt)
            if "_ASAN" in src_if and "otcc_rt.py ASan mode mismatch" in src_if:
                continue
            body_stmts.append(stmt)
        elif not is_rt and isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Call):
            fn = stmt.value.func
            if isinstance(fn, ast.Name) and fn.id == "_link" and len(stmt.value.args) >= 2:
                a0, a1 = stmt.value.args[0], stmt.value.args[1]
                if isinstance(a0, ast.Name) and isinstance(a1, ast.Constant) and isinstance(a1.value, str):
                    ext_links.append({"mod": a0.id, "sym": a1.value})
                    continue
            tgts = _assign_targets(stmt)
            if tgts == ["_EXPORTS"] and stmt.value.args and isinstance(stmt.value.args[0], (ast.List, ast.Tuple, ast.Set)):
                for elt in stmt.value.args[0].elts:
                    if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                        exports.append(elt.value)
                continue
            if tgts == ["_IMPORTS"] and stmt.value.args and isinstance(stmt.value.args[0], (ast.List, ast.Tuple, ast.Set)):
                for elt in stmt.value.args[0].elts:
                    if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                        ext_links.append({"mod": "", "sym": elt.value})
                continue
            if tgts in (["__all__"], ["_LMAP"], ["_CFILE"], ["_LBASE"]):
                continue
            body_stmts.append(stmt)
        else:
            if not is_rt and isinstance(stmt, ast.Assign):
                tgts = _assign_targets(stmt)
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
            if stmt.name == "main":
                main_arity = len(stmt.args.args)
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
    ext_sym_names = {e["sym"] for e in ext_links}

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
        sym_refs: set[str] = set()
        excl = set(provides)

        for n in used:
            if n in excl:
                continue
            if n in sym_to_id:
                deps.add(sym_to_id[n])
            elif n in imports:
                imps.add(imports[n])
            elif not is_rt:
                if n in ext_sym_names:
                    sym_refs.add(n)
                else:
                    ext_refs.add(n)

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
        if not is_rt and sym_refs:
            sec["ext_syms"] = sorted(sym_refs)
        sections.append(sec)

    if is_rt:
        exports = sorted(sym_to_id.keys())

    return sections, exports, init_ids, ext_links, main_arity


def pack_rt(rt_path: Path, *, asan: int = 0) -> dict[str, Any]:
    src = rt_path.read_text(encoding="utf-8")
    sections, exports, init_ids, _, _ = _parse_granules("rt", src, is_rt=True)
    h = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16]
    return {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "archive",
        "name": "otcc_rt",
        "asan": asan,
        "min_python": "3.8",
        "sha256": h,
        "exports": {sym: f"rt:{sym}" for sym in exports},
        "init": init_ids,
        "sections": sections,
        "entry": None,
    }


def pack_mod(
    mod_path: Path,
    name: str | None = None,
    *,
    shared: bool = False,
    soname: str | None = None,
) -> dict[str, Any]:
    mod_name = name or mod_path.stem
    src = mod_path.read_text(encoding="utf-8")
    sections, exports, init_ids, ext_links, main_arity = _parse_granules(mod_name, src, is_rt=False)
    h = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16]
    obj: dict[str, Any] = {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "shared" if shared else "object",
        "name": mod_name,
        "min_python": "3.8",
        "sha256": h,
        "exports": {sym: f"{mod_name}:{sym}" for sym in exports},
        "ext_links": ext_links,
        "init": init_ids,
        "sections": sections,
        "entry": None,
    }
    if shared:
        obj["soname"] = soname or f"lib{mod_name}.so"
    if main_arity is not None:
        obj["main_arity"] = main_arity
    return obj


_PAYLOAD_MARK = b"\n#PYELF1_PAYLOAD\n#"

_EXEC_STUB = (
    "#!/usr/bin/env python3\n"
    "import base64 as _b, json as _j, os as _o, sys as _s, types as _t, zlib as _z\n"
    "from pathlib import Path as _P\n"
    "def _lp(p):\n"
    " d=p.read_bytes()\n"
    " m=b'\\n#PYELF1_PAYLOAD\\n#'\n"
    " i=d.find(m)\n"
    " if i>=0: d=_b.b64decode(d[i+len(m):])\n"
    " if d.startswith(b'PYELF1Z\\n'): d=_z.decompress(d[8:])\n"
    " return _j.loads(d.decode('utf-8'))\n"
    "def _fs(sn,ds):\n"
    " for d in ds:\n"
    "  c=d/sn\n"
    "  if c.is_file(): return c\n"
    " _s.stderr.write(f'error while loading shared libraries: {sn}: cannot open shared object file: No such file or directory\\n')\n"
    " _s.exit(127)\n"
    "def _ml(o,dn):\n"
    " fs=o['files']; pk=_t.ModuleType('libpy'); pk.__path__=[]; pk.__package__='libpy'; pk.__file__=f'<pyelf:{dn}:libpy/__init__.py>'; _s.modules['libpy']=pk\n"
    " for sb in ('alloc','stdio','libc','libm','process'):\n"
    "  fl=f'libpy.{sb}'\n"
    "  if fl not in fs: continue\n"
    "  md=_t.ModuleType(fl); md.__package__='libpy'; md.__file__=f'<pyelf:{dn}:libpy/{sb}.py>'; _s.modules[fl]=md\n"
    "  exec(compile(fs[fl],md.__file__,'exec'),md.__dict__); setattr(pk,sb,md)\n"
    " if 'libpy' in fs: exec(compile(fs['libpy'],pk.__file__,'exec'),pk.__dict__)\n"
    " rm=None\n"
    " if 'otcc_rt' in fs:\n"
    "  rm=_t.ModuleType('otcc_rt'); rm.__file__=f'<pyelf:{dn}:otcc_rt.py>'; exec(compile(fs['otcc_rt'],rm.__file__,'exec'),rm.__dict__); _s.modules['otcc_rt']=rm\n"
    " return rm\n"
    "def _rm(o):\n"
    " im,sn=[],set()\n"
    " for sc in o['sections']:\n"
    "  for x in sc.get('imports',()):\n"
    "   if x not in sn: sn.add(x); im.append(x)\n"
    " pt=(['\\n'.join(im)] if im else [])+['from otcc_rt import *']+[sc['body'] for sc in o['sections']]\n"
    " pt.append(f'_EXPORTS = frozenset({sorted(o.get(\"exports\",{}).keys())!r})')\n"
    " return '\\n'.join(pt)+'\\n'\n"
    "def _main():\n"
    " me=_P(__file__).resolve(); o=_lp(me); nd=o.get('needed',[])\n"
    " ds=[]\n"
    " for rp in o.get('rpath',()):\n"
    "  r=_P(rp.replace('$ORIGIN',str(me.parent)).replace('${ORIGIN}',str(me.parent)))\n"
    "  ds.append(r if r.is_absolute() else (me.parent/r).resolve())\n"
    "  if not r.is_absolute(): ds.append(r)\n"
    " for ev in ('PYELF_LIBRARY_PATH','LD_LIBRARY_PATH'):\n"
    "  for e in _o.environ.get(ev,'').split(_o.pathsep):\n"
    "   if e: ds.append(_P(e))\n"
    " ds.append(me.parent); ds.append(_P.cwd())\n"
    " rt=[x for x in o['sections'] if x['module']=='rt']; ap=[x for x in o['sections'] if x['module']!='rt']\n"
    " ns={'__name__':'__main__','__file__':str(me)}\n"
    " ri,sn=[],set()\n"
    " for x in o.get('extra_imports',()):\n"
    "  if x not in sn: sn.add(x); ri.append(x)\n"
    " for sc in rt:\n"
    "  for x in sc.get('imports',()):\n"
    "   if x not in sn: sn.add(x); ri.append(x)\n"
    " if rt:\n"
    "  rc='\\n'.join((['\\n'.join(ri)] if ri else [])+[sc['body'] for sc in rt])\n"
    "  exec(compile(rc,f'<pyelf:{me.name}:rt>','exec'),ns)\n"
    "  if nd:\n"
    "   rm=_t.ModuleType('otcc_rt'); rm.__file__=f'<pyelf:{me.name}:rt>'\n"
    "   for k in o.get('rt_exports',()):\n"
    "    if k in ns: rm.__dict__[k]=ns[k]\n"
    "   _s.modules['otcc_rt']=rm\n"
    " if nd:\n"
    "  for dp in nd:\n"
    "   sp=_fs(dp['soname'],ds); so=_lp(sp)\n"
    "   if so.get('kind')=='libpy':\n"
    "    rm=_ml(so,dp['soname'])\n"
    "    if rm is not None and not o.get('raw_script'):\n"
    "     for k in getattr(rm,'__all__',()): ns[k]=rm.__dict__[k]\n"
    "    continue\n"
    "   sm=_t.ModuleType(dp['mod']); sm.__file__=f'<pyelf:{dp[\"soname\"]}>'\n"
    "   exec(compile(_rm(so),sm.__file__,'exec'),sm.__dict__); _s.modules[dp['mod']]=sm\n"
    "   pf=o.get('sym_prefix','')\n"
    "   if dp.get('syms'):\n"
    "    for sy in dp['syms']:\n"
    "     if not hasattr(sm,sy): _s.stderr.write(f'undefined symbol {sy!r} in {dp[\"soname\"]}\\n'); _s.exit(127)\n"
    "     ns[pf+sy]=getattr(sm,sy)\n"
    "   elif o.get('raw_script'):\n"
    "    for sy in so.get('exports',{}):\n"
    "     if hasattr(sm,sy): ns[pf+sy]=getattr(sm,sy)\n"
    " ai,sn=[],set()\n"
    " for sc in ap:\n"
    "  for x in sc.get('imports',()):\n"
    "   if x not in sn: sn.add(x); ai.append(x)\n"
    " ac='\\n'.join((['\\n'.join(ai)] if ai else [])+[sc['body'] for sc in ap]+[o['entry']['code']])\n"
    " exec(compile(ac,str(me),'exec'),ns)\n"
    "_main()\n"
    "raise SystemExit(0)\n"
).encode("utf-8")

def object_to_shared(obj: dict[str, Any], *, soname: str | None = None) -> dict[str, Any]:
    """Convert an ET_REL object PyELF to an ET_DYN shared PyELF."""
    sh = dict(obj)
    sh["kind"] = "shared"
    sh["soname"] = soname or f"lib{obj['name']}.so"
    return sh


def merge_objects_to_shared(
    obj_list: list[dict[str, Any]],
    *,
    soname: str,
    name: str | None = None,
) -> dict[str, Any]:
    """Merge 1 or more ET_REL objects into a single ET_DYN shared library."""
    if len(obj_list) == 1:
        return object_to_shared(obj_list[0], soname=soname)
    exports: dict[str, str] = {}
    sections: list[dict[str, Any]] = []
    init_ids: list[str] = []
    ext_links: list[dict[str, str]] = []
    h = hashlib.sha256()
    for obj in obj_list:
        h.update(obj.get("sha256", "").encode("utf-8"))
        for sym, gid in obj.get("exports", {}).items():
            if sym in exports:
                raise ValueError(f"Duplicate symbol '{sym}' while building shared library '{soname}'")
            exports[sym] = gid
        init_ids.extend(obj.get("init", ()))
        for s in obj["sections"]:
            sections.append(dict(s))
    # Resolve intra-library ext_syms -> deps
    for s in sections:
        rem_ext: list[str] = []
        deps = list(s.get("deps", ()))
        for esym in s.get("ext_syms", ()):
            if esym in exports:
                if exports[esym] not in deps:
                    deps.append(exports[esym])
            else:
                rem_ext.append(esym)
                ext_links.append({"mod": "", "sym": esym})
        s["deps"] = sorted(deps)
        if rem_ext:
            s["ext_syms"] = sorted(rem_ext)
        else:
            s.pop("ext_syms", None)
    lib_name = name or (soname[3:-3] if soname.startswith("lib") and soname.endswith(".so") else Path(soname).stem)
    return {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "shared",
        "name": lib_name,
        "soname": soname,
        "min_python": "3.8",
        "sha256": h.hexdigest()[:16],
        "exports": exports,
        "ext_links": ext_links,
        "init": init_ids,
        "sections": sections,
        "entry": None,
    }


def save_pyelf(obj: dict[str, Any], path: Path, *, compress: bool = False, executable: bool | None = None) -> int:
    raw = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    payload = (ZLIB_HEADER + zlib.compress(raw, 9)) if compress else raw
    is_exec = (obj.get("kind") == "exec") if executable is None else executable
    if is_exec:
        data = _EXEC_STUB + _PAYLOAD_MARK + base64.b64encode(payload) + b"\n"
        path.write_bytes(data)
        path.chmod(0o755)
    else:
        data = payload
        path.write_bytes(data)
    return len(data)


def load_pyelf(path: Path) -> dict[str, Any]:
    data = path.read_bytes()
    idx = data.find(_PAYLOAD_MARK)
    if idx >= 0:
        data = base64.b64decode(data[idx + len(_PAYLOAD_MARK):])
    raw = zlib.decompress(data[len(ZLIB_HEADER):]) if data.startswith(ZLIB_HEADER) else data
    obj = json.loads(raw.decode("utf-8"))
    if obj.get("magic") != MAGIC or obj.get("abi") != ABI_VERSION:
        raise ValueError(f"Unsupported PyELF: magic={obj.get('magic')} abi={obj.get('abi')}")
    return obj


def _strip_main_boilerplate(main_src: str, mod_names: set[str]) -> tuple[str, list[tuple[str, str]], list[str]]:
    tree = ast.parse(main_src)
    linked_syms: list[tuple[str, str]] = []
    extra_imports: list[str] = []
    kept: list[ast.stmt] = []

    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom) and stmt.module == "otcc_rt":
            continue
        if isinstance(stmt, ast.Import):
            rem = [a for a in stmt.names if a.name not in mod_names]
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


def link_objects(
    rt_arch: dict[str, Any] | None,
    obj_list: list[dict[str, Any]],
    *,
    shared_libs: list[dict[str, Any]] | None = None,
    rpath: list[str] | None = None,
    entry_sym: str = "main",
    use_libpy: bool = False,
    libpy_soname: str = "libpy.so",
) -> tuple[dict[str, Any], str, dict[str, Any]]:
    """Link ET_REL objects + optional ET_DYN shared libs + otcc_rt into ET_EXEC / standalone .py.

    Shared libs are NOT embedded: only DT_NEEDED entries are recorded, and resolved
    dynamically at runtime by `exec_pyelf`.
    """
    shared_libs = shared_libs or []
    rpath = rpath or []

    # Build global symbol table across static objects and shared libraries
    static_sym_owner: dict[str, tuple[dict[str, Any], str]] = {}
    for obj in obj_list:
        for sym, gid in obj.get("exports", {}).items():
            if sym in static_sym_owner:
                raise ValueError(f"Duplicate symbol '{sym}' in objects '{static_sym_owner[sym][0]['name']}' and '{obj['name']}'")
            static_sym_owner[sym] = (obj, gid)

    shared_sym_owner: dict[str, dict[str, Any]] = {}
    for sh in shared_libs:
        for sym in sh.get("exports", {}):
            shared_sym_owner.setdefault(sym, sh)

    if entry_sym not in static_sym_owner:
        raise KeyError(f"Undefined reference to entry symbol '{entry_sym}'")

    entry_obj, entry_gid = static_sym_owner[entry_sym]
    main_arity = entry_obj.get("main_arity", 0)

    # Index all static granules by id
    all_obj_by_id: dict[str, dict[str, Any]] = {}
    for obj in obj_list:
        for s in obj["sections"]:
            all_obj_by_id[s["id"]] = s

    # GC-sections BFS starting from entry_gid across all static objects
    needed_gids: set[str] = {entry_gid}
    for obj in obj_list:
        needed_gids.update(obj.get("init", ()))
    queue: list[str] = list(needed_gids)
    needed_shared: dict[str, set[str]] = {}   # soname -> set of referenced symbols

    while queue:
        cur = queue.pop()
        sec = all_obj_by_id[cur]
        for dep in sec.get("deps", ()):
            if dep in all_obj_by_id and dep not in needed_gids:
                needed_gids.add(dep)
                queue.append(dep)
        for esym in sec.get("ext_syms", ()):
            if esym in static_sym_owner:
                _, target_gid = static_sym_owner[esym]
                if target_gid not in needed_gids:
                    needed_gids.add(target_gid)
                    queue.append(target_gid)
            elif esym in shared_sym_owner:
                sh = shared_sym_owner[esym]
                needed_shared.setdefault(sh["soname"], set()).add(esym)
            else:
                raise KeyError(f"Undefined reference to '{esym}' (referenced by {cur})")

    selected_obj_secs: list[dict[str, Any]] = []
    rt_roots: set[str] = {"_run_main"}
    stats: dict[str, Any] = {}
    for obj in obj_list:
        kept = [s for s in obj["sections"] if s["id"] in needed_gids]
        selected_obj_secs.extend(kept)
        stats[f"{obj['name']}_kept"] = len(kept)
        stats[f"{obj['name']}_total"] = len(obj["sections"])
        for s in kept:
            rt_roots.update(s.get("rt_refs", ()))

    # If use_libpy=True, runtime lives in external shared libpy.so (0 embedded rt sections).
    # Else if dynamic shared libraries are linked, include full otcc_rt; otherwise tree-shake.
    if use_libpy:
        selected_rt_secs = []
        stats["rt_kept"] = 0
        stats["rt_total"] = 0
    elif needed_shared:
        assert rt_arch is not None
        selected_rt_secs = list(rt_arch["sections"])
        stats["rt_kept"] = len(selected_rt_secs)
        stats["rt_total"] = len(rt_arch["sections"])
    else:
        assert rt_arch is not None
        rt_by_id = {s["id"]: s for s in rt_arch["sections"]}
        rt_sym_map: dict[str, str] = {}
        for s in rt_arch["sections"]:
            for p in s.get("provides", ()):
                rt_sym_map[p] = s["id"]
        rt_needed: set[str] = set(rt_arch.get("init", ()))
        for n in rt_roots:
            if n in rt_sym_map:
                rt_needed.add(rt_sym_map[n])
        if (rt_roots & _VIEW_NAMES) and "rt:__init_views" in rt_by_id:
            rt_needed.add("rt:__init_views")
        q2 = list(rt_needed)
        while q2:
            c = q2.pop()
            for d in rt_by_id[c].get("deps", ()):
                if d in rt_by_id and d not in rt_needed:
                    rt_needed.add(d)
                    q2.append(d)
        selected_rt_secs = [s for s in rt_arch["sections"] if s["id"] in rt_needed]
        stats["rt_kept"] = len(selected_rt_secs)
        stats["rt_total"] = len(rt_arch["sections"])

    needed_entries: list[dict[str, Any]] = []
    sh_by_soname = {sh["soname"]: sh for sh in shared_libs}
    for soname, syms in sorted(needed_shared.items()):
        sh = sh_by_soname[soname]
        needed_entries.append({
            "soname": soname,
            "mod": sh["name"],
            "syms": sorted(syms),
        })
    if needed_entries:
        stats["needed"] = [e["soname"] for e in needed_entries]

    entry_code = (
        f"if __name__ == '__main__':\n"
        f"    _run_main({entry_sym}, {2 if main_arity >= 2 else 0})\n"
    )

    all_secs = selected_rt_secs + selected_obj_secs
    imports: list[str] = []
    seen_imp: set[str] = set()
    for s in all_secs:
        for imp in s.get("imports", ()):
            if imp not in seen_imp:
                seen_imp.add(imp); imports.append(imp)

    parts: list[str] = []
    if imports:
        parts.append("\n".join(imports))
    for s in all_secs:
        parts.append(s["body"])
    parts.append(entry_code)
    standalone_py = "\n".join(parts)

    if use_libpy:
        needed_entries = [{"soname": libpy_soname, "mod": "libpy", "syms": []}] + needed_entries
        stats["needed"] = [e["soname"] for e in needed_entries]

    exe_obj: dict[str, Any] = {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "exec",
        "name": "a.pyelf",
        "min_python": rt_arch.get("min_python", "3.8") if rt_arch is not None else "3.8",
        "sha256": hashlib.sha256(standalone_py.encode("utf-8")).hexdigest()[:16],
        "exports": {},
        "init": [],
        "needed": needed_entries,
        "rpath": list(rpath),
        "use_libpy": use_libpy,
        "rt_exports": sorted(rt_arch.get("exports", {}).keys()) if (needed_entries and rt_arch is not None) else [],
        "sections": all_secs,
        "extra_imports": [],
        "entry": {"name": entry_sym, "code": entry_code},
    }
    return exe_obj, standalone_py, stats


def link_executable(
    rt_arch: dict[str, Any],
    mod_objs: list[dict[str, Any]],
    main_src: str,
) -> tuple[dict[str, Any], str, dict[str, int]]:
    """Static linker (--gc-sections): link otcc_rt + object modules + raw --use-rt main.py."""
    mods_by_name = {m["name"]: m for m in mod_objs}
    cleaned_main, linked_syms, extra_imports = _strip_main_boilerplate(main_src, set(mods_by_name))
    main_names = _names_in_node(ast.parse(cleaned_main))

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

    rt_by_id = {s["id"]: s for s in rt_arch["sections"]}
    rt_sym_map: dict[str, str] = {}
    for s in rt_arch["sections"]:
        for p in s.get("provides", ()):
            rt_sym_map[p] = s["id"]

    rt_needed: set[str] = set(rt_arch.get("init", ()))
    for n in main_names | rt_roots:
        if n in rt_sym_map:
            rt_needed.add(rt_sym_map[n])
    if ((main_names | rt_roots) & _VIEW_NAMES) and "rt:__init_views" in rt_by_id:
        rt_needed.add("rt:__init_views")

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
        "needed": [],
        "rpath": [],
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
    elif obj.get("kind") in ("object", "shared"):
        exps = sorted(obj.get("exports", {}).keys())
        parts.append(f"_EXPORTS = frozenset({exps!r})")
    return "\n".join(parts) + "\n"


def _find_shared_lib(soname: str, search_dirs: list[Path]) -> Path:
    for d in search_dirs:
        cand = d / soname
        if cand.is_file():
            return cand
    raise RuntimeError(
        f"error while loading shared libraries: {soname}: cannot open shared object file: No such file or directory"
    )


def mount_pyelf_modules(rt_path: Path, mod_paths: list[Path]) -> None:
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



def pack_libpy(
    libpy_dir: Path,
    *,
    soname: str = "libpy.so",
    otcc_adapter: Path | None = None,
) -> dict[str, Any]:
    """Pack unified LibPy package + otcc_libpy_rt adapter into a PYELF1 shared runtime."""
    order = [
        ("libpy.alloc", libpy_dir / "alloc.py"),
        ("libpy.stdio", libpy_dir / "stdio.py"),
        ("libpy.libc", libpy_dir / "libc.py"),
        ("libpy.libm", libpy_dir / "libm.py"),
        ("libpy.process", libpy_dir / "process.py"),
        ("libpy", libpy_dir / "__init__.py"),
    ]
    adapter = otcc_adapter or (Path(__file__).resolve().parent / "otcc_libpy_rt.py")
    if adapter.is_file():
        order.append(("otcc_rt", adapter))
    files: dict[str, str] = {}
    h = hashlib.sha256()
    for mod_name, fpath in order:
        if not fpath.is_file():
            raise FileNotFoundError(f"pack_libpy: missing {fpath}")
        text = fpath.read_text(encoding="utf-8")
        files[mod_name] = text
        h.update(mod_name.encode("utf-8") + b"\0" + text.encode("utf-8"))
    return {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "libpy",
        "name": "libpy",
        "soname": soname,
        "min_python": "3.8",
        "sha256": h.hexdigest()[:16],
        "exports": {},
        "init": [],
        "needed": [],
        "rpath": [],
        "sections": [],
        "files": files,
    }


def _mount_libpy_pkg(obj: dict[str, Any], display_name: str) -> types.ModuleType | None:
    """Mount packed LibPy package and otcc_rt adapter into sys.modules."""
    files: dict[str, str] = obj["files"]
    pkg = types.ModuleType("libpy")
    pkg.__path__ = []  # type: ignore[attr-defined]
    pkg.__package__ = "libpy"
    pkg.__file__ = f"<pyelf:{display_name}:libpy/__init__.py>"
    sys.modules["libpy"] = pkg

    for sub in ("alloc", "stdio", "libc", "libm", "process"):
        full = f"libpy.{sub}"
        if full not in files:
            continue
        mod = types.ModuleType(full)
        mod.__package__ = "libpy"
        mod.__file__ = f"<pyelf:{display_name}:libpy/{sub}.py>"
        sys.modules[full] = mod
        exec(compile(files[full], mod.__file__, "exec"), mod.__dict__)
        setattr(pkg, sub, mod)

    if "libpy" in files:
        exec(compile(files["libpy"], pkg.__file__, "exec"), pkg.__dict__)

    rt_mod: types.ModuleType | None = None
    if "otcc_rt" in files:
        rt_mod = types.ModuleType("otcc_rt")
        rt_mod.__file__ = f"<pyelf:{display_name}:otcc_rt.py>"
        exec(compile(files["otcc_rt"], rt_mod.__file__, "exec"), rt_mod.__dict__)
        sys.modules["otcc_rt"] = rt_mod
    return rt_mod


def pack_exec_script(
    py_path: Path,
    *,
    needed: list[str],
    rpath: list[str] | None = None,
    name: str | None = None,
    sym_prefix: str = "",
) -> dict[str, Any]:
    """Pack a compiler-generated Python script (e.g. pcc -use-libpy) as a PYELF1 exec."""
    code = py_path.read_text(encoding="utf-8")
    deps = []
    for sn in needed:
        m = sn[:-3] if sn.endswith(".so") else sn
        if m.startswith("lib") and m != "libpy":
            m = m[3:]
        deps.append({"soname": sn, "mod": m, "syms": []})
    return {
        "magic": MAGIC,
        "abi": ABI_VERSION,
        "kind": "exec",
        "name": name or py_path.stem,
        "min_python": "3.8",
        "sha256": hashlib.sha256(code.encode("utf-8")).hexdigest()[:16],
        "exports": {},
        "init": [],
        "needed": deps,
        "rpath": list(rpath or ()),
        "use_libpy": True,
        "raw_script": True,
        "sym_prefix": sym_prefix,
        "rt_exports": [],
        "sections": [],
        "extra_imports": [],
        "entry": {"name": "__main__", "code": code},
    }

def exec_pyelf_obj(
    obj: dict[str, Any],
    argv: list[str],
    *,
    origin_dir: Path | None = None,
    display_name: str = "a.pyelf",
    extra_lib_dirs: list[Path] | None = None,
) -> int:
    """Execute an in-memory `kind="exec"` PYELF1 object, dynamically loading any DT_NEEDED .so."""
    if obj.get("kind") != "exec" or not obj.get("entry"):
        raise ValueError(f"{display_name} is not a PyELF executable (kind={obj.get('kind')})")

    needed = obj.get("needed", [])
    rt_secs = [s for s in obj["sections"] if s["module"] == "rt"]
    app_secs = [s for s in obj["sections"] if s["module"] != "rt"]

    ns: dict[str, Any] = {"__name__": "__main__", "__file__": f"<pyelf:{display_name}>"}

    # 1. Execute runtime sections first (and expose as sys.modules["otcc_rt"] if DT_NEEDED is present)
    rt_imports: list[str] = []
    seen_imp: set[str] = set()
    for imp in obj.get("extra_imports", ()):
        if imp not in seen_imp:
            seen_imp.add(imp); rt_imports.append(imp)
    for s in rt_secs:
        for imp in s.get("imports", ()):
            if imp not in seen_imp:
                seen_imp.add(imp); rt_imports.append(imp)

    rt_parts = (["\n".join(rt_imports)] if rt_imports else []) + [s["body"] for s in rt_secs]
    rt_src = "\n".join(rt_parts) + "\n"
    exec(compile(rt_src, f"<pyelf:{display_name}:crt0>", "exec"), ns)

    if needed:
        # Build ld-linux.so search path: rpath -> PYELF_LIBRARY_PATH -> extra_lib_dirs -> origin_dir -> cwd
        search_dirs: list[Path] = []
        base_dir = origin_dir or Path.cwd()
        for rp in obj.get("rpath", ()):
            rp_exp = rp.replace("$ORIGIN", str(base_dir)).replace("${ORIGIN}", str(base_dir))
            p = Path(rp_exp)
            search_dirs.append(p if p.is_absolute() else (base_dir / p).resolve())
            if not p.is_absolute():
                search_dirs.append(p)
        for env_var in ("PYELF_LIBRARY_PATH", "LD_LIBRARY_PATH"):
            env_lp = os.environ.get(env_var, "")
            if env_lp:
                for item in env_lp.split(os.pathsep):
                    if item:
                        search_dirs.append(Path(item))
        for d in extra_lib_dirs or ():
            search_dirs.append(d)
        if origin_dir is not None:
            search_dirs.append(origin_dir)
        search_dirs.append(Path.cwd())

        if not obj.get("use_libpy"):
            rt_mod = types.ModuleType("otcc_rt")
            rt_mod.__file__ = f"<pyelf:{display_name}:otcc_rt>"
            rt_mod.__dict__.update(ns)
            rt_exps = obj.get("rt_exports") or [k for k in ns if k not in ("__name__", "__file__", "__builtins__")]
            rt_mod.__all__ = rt_exps
            sys.modules["otcc_rt"] = rt_mod

        sym_prefix = obj.get("sym_prefix", "")
        raw_script = bool(obj.get("raw_script", False))

        # Dynamically load each DT_NEEDED library (libpy runtime first if present)
        for dep in needed:
            soname = dep["soname"]
            so_path = _find_shared_lib(soname, search_dirs)
            sh_obj = load_pyelf(so_path)
            kind = sh_obj.get("kind")
            if kind == "libpy":
                rt_mod = _mount_libpy_pkg(sh_obj, so_path.name)
                if rt_mod is not None and not raw_script:
                    for k in getattr(rt_mod, "__all__", ()):
                        ns[k] = getattr(rt_mod, k)
                continue
            if kind not in ("shared", "object"):
                raise RuntimeError(f"{so_path}: not a shared PyELF object (kind={kind})")
            mod = types.ModuleType(dep["mod"])
            mod.__file__ = f"<pyelf:{so_path.name}>"
            msrc = _render_module_from_pyelf(sh_obj, import_rt=True)
            exec(compile(msrc, mod.__file__, "exec"), mod.__dict__)
            sys.modules[dep["mod"]] = mod
            req_syms = dep.get("syms") or []
            if req_syms:
                for sym in req_syms:
                    if not hasattr(mod, sym):
                        raise RuntimeError(f"undefined symbol '{sym}' in shared library '{soname}'")
                    ns[sym_prefix + sym] = getattr(mod, sym)
            elif raw_script:
                for sym in sh_obj.get("exports", ()):
                    if hasattr(mod, sym):
                        ns[sym_prefix + sym] = getattr(mod, sym)

    # 2. Execute application object sections + entry point
    app_imports: list[str] = []
    for s in app_secs:
        for imp in s.get("imports", ()):
            if imp not in seen_imp:
                seen_imp.add(imp); app_imports.append(imp)
    app_parts = (["\n".join(app_imports)] if app_imports else []) + [s["body"] for s in app_secs] + [obj["entry"]["code"]]
    app_src = "\n".join(app_parts) + "\n"

    old_argv = sys.argv
    sys.argv = [display_name] + argv
    try:
        try:
            exec(compile(app_src, ns["__file__"], "exec"), ns)
            return 0
        except SystemExit as e:
            return int(e.code) if isinstance(e.code, int) else (0 if e.code is None else 1)
    finally:
        sys.argv = old_argv


def exec_pyelf(path: Path, argv: list[str]) -> int:
    obj = load_pyelf(path)
    return exec_pyelf_obj(obj, argv, origin_dir=path.resolve().parent, display_name=str(path))


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(__doc__.strip())
        return 0
    cmd, rest = args[0], args[1:]

    if cmd == "pack-libpy":
        libpy_dir = Path(rest[0]); out = Path("libpy.so"); comp = True; soname = None
        i = 1
        while i < len(rest):
            if rest[i] == "-o": out = Path(rest[i + 1]); i += 2
            elif rest[i] == "--soname": soname = rest[i + 1]; i += 2
            elif rest[i] == "-z": comp = True; i += 1
            elif rest[i] == "--no-z": comp = False; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        obj = pack_libpy(libpy_dir, soname=soname or out.name)
        n = save_pyelf(obj, out, compress=comp)
        print(f"packed libpy ({len(obj['files'])} modules) -> {out} ({n} B, sha256={obj['sha256']})")
        return 0

    if cmd == "pack-exec":
        src_p = Path(rest[0]); out = src_p.with_suffix(""); comp = True
        needed_l: list[str] = []; rpath_l: list[str] = []; sym_prefix = ""; name = None
        i = 1
        while i < len(rest):
            if rest[i] == "-o": out = Path(rest[i + 1]); i += 2
            elif rest[i] == "--needed": needed_l.append(rest[i + 1]); i += 2
            elif rest[i] == "--rpath": rpath_l.append(rest[i + 1]); i += 2
            elif rest[i] == "--sym-prefix": sym_prefix = rest[i + 1]; i += 2
            elif rest[i] == "--name": name = rest[i + 1]; i += 2
            elif rest[i] == "-z": comp = True; i += 1
            elif rest[i] == "--no-z": comp = False; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        obj = pack_exec_script(src_p, needed=needed_l, rpath=rpath_l, name=name or out.name, sym_prefix=sym_prefix)
        n = save_pyelf(obj, out, compress=comp)
        print(f"packed exec '{obj['name']}' (DT_NEEDED={needed_l}) -> {out} ({n} B)")
        return 0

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
        src = Path(rest[0]); out = src.with_suffix(".o"); comp = False
        name = None; shared = False; soname = None
        i = 1
        while i < len(rest):
            if rest[i] == "-o": out = Path(rest[i + 1]); i += 2
            elif rest[i] == "--name": name = rest[i + 1]; i += 2
            elif rest[i] == "--shared": shared = True; i += 1
            elif rest[i] == "--soname": soname = rest[i + 1]; i += 2
            elif rest[i] == "-z": comp = True; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        obj = pack_mod(src, name=name, shared=shared, soname=soname)
        n = save_pyelf(obj, out, compress=comp)
        print(f"packed {obj['kind']} '{obj['name']}' {len(obj['sections'])} granules (exports={sorted(obj['exports'])}) -> {out} ({n} B)")
        return 0

    if cmd == "info":
        obj = load_pyelf(Path(rest[0]))
        print(f"PYELF1 abi={obj['abi']} kind={obj['kind']} name={obj.get('name')} sha256={obj['sha256']} sections={len(obj['sections'])}")
        if obj.get("soname"):
            print(f"soname: {obj['soname']}")
        if obj.get("needed"):
            print("DT_NEEDED:", [d["soname"] for d in obj["needed"]])
        if obj.get("rpath"):
            print("DT_RPATH:", obj["rpath"])
        if obj.get("exports"):
            exps = sorted(obj["exports"].keys())
            print("exports:", ", ".join(exps[:20]), "..." if len(exps) > 20 else "")
        return 0

    if cmd == "link":
        rt_p: Path | None = None; mod_ps: list[Path] = []; sh_ps: list[Path] = []
        rpath: list[str] = []; main_p: Path | None = None
        out_py: Path | None = None; out_exec: Path | None = None; comp = False
        i = 0
        while i < len(rest):
            if rest[i] == "--rt": rt_p = Path(rest[i + 1]); i += 2
            elif rest[i] in ("--mod", "--obj"): mod_ps.append(Path(rest[i + 1])); i += 2
            elif rest[i] == "--shared": sh_ps.append(Path(rest[i + 1])); i += 2
            elif rest[i] == "--rpath": rpath.append(rest[i + 1]); i += 2
            elif rest[i] == "--main": main_p = Path(rest[i + 1]); i += 2
            elif rest[i] == "-o": out_py = Path(rest[i + 1]); i += 2
            elif rest[i] == "--exec-out": out_exec = Path(rest[i + 1]); i += 2
            elif rest[i] == "-z": comp = True; i += 1
            else: raise SystemExit(f"unknown arg: {rest[i]}")
        if rt_p is None:
            raise SystemExit("link requires --rt")
        rt_arch = load_pyelf(rt_p)
        if main_p is not None:
            exe_obj, standalone_py, stats = link_executable(
                rt_arch, [load_pyelf(p) for p in mod_ps], main_p.read_text(encoding="utf-8")
            )
        else:
            exe_obj, standalone_py, stats = link_objects(
                rt_arch, [load_pyelf(p) for p in mod_ps],
                shared_libs=[load_pyelf(p) for p in sh_ps], rpath=rpath,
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
            try:
                return exec_pyelf(exe_p, s_args)
            except RuntimeError as e:
                print(f"pyelf: {e}", file=sys.stderr)
                return 127

    raise SystemExit(f"unknown command: {cmd}")


if __name__ == "__main__":
    raise SystemExit(main())
