#!/usr/bin/env -S uv run --managed-python --python 3.13 --with tomlkit --script
"""Merge first-party crates into modules of other crates, for build-time experiments.

    merge_crates.py plan  --repo DIR --limit N --mode absorb-only|greedy --out plan.json
    merge_crates.py apply --repo DIR --plan plan.json

`absorb-only` folds a crate into its single dependent (normal and build
edges, any target) while the merged crate stays within N lines of
src/**/*.rs. `greedy` then also folds crates with several dependents into
their smallest dependent, which makes the other dependents wait on it.

Crate `bald-a` absorbed into `bald-b` becomes module `bald_b::bald_a`; its
src/lib.rs becomes src/bald_a/mod.rs. `crate::` and `$crate::` inside it,
and every path naming the old crate anywhere in the workspace, are
rewritten. Tests, benches and examples move to `<kind>_<ident>/` with
explicit targets. Only for experiments: fixture paths of moved tests are
not fixed, and the result is checked with `cargo check`, not test runs.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import tomlkit

STANDARD_ENTRIES = {"Cargo.toml", "src", "tests", "benches", "examples", "README.md", "LICENSE"}
DEP_TABLES = ("dependencies", "dev-dependencies", "build-dependencies")
BY_IDENT = {}
INCLUDE = re.compile(r'(include(?:_str|_bytes)?!\(\s*)"([^"]+)"')
IDENT = re.compile(r"(\$crate|crate|[A-Za-z_][A-Za-z0-9_]*)")
CRATE_LEVEL_ONLY = re.compile(r"^#!\[(no_std|no_main|feature|recursion_limit|crate_type|crate_name|type_length_limit)\b")
FEATURE_CFG_ATTR = re.compile(r"^#!\[cfg_attr\(.*\bfeature\(")
NO_STD_CFG_ATTR = re.compile(r"^#!\[cfg_attr\(.*\bno_std\)\]")
EXTERN_CRATE = re.compile(r"^((?:#\[cfg\(test\)\]\n)?extern crate (?:alloc|std|core);)[ \t]*\n?", re.M)


def ident(name):
    return name.replace("-", "_")


def src_lines(crate_dir):
    return sum(len(p.read_bytes().splitlines()) for p in (crate_dir / "src").rglob("*.rs"))


def rs_files(crate_dir):
    for sub in ("src", "tests", "benches", "examples"):
        d = crate_dir / sub
        if d.is_dir():
            for p in sorted(d.rglob("*.rs")):
                # Binaries are crates of their own and name the library from outside.
                rel = p.relative_to(d).parts
                kind = "bin" if sub == "src" and (rel == ("main.rs",) or rel[0] == "bin") else sub
                yield (kind, p)
    if (crate_dir / "build.rs").is_file():
        yield ("build", crate_dir / "build.rs")


def metadata(repo):
    out = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--offline", "--format-version", "1"],
        cwd=repo, check=True, capture_output=True, text=True,
    ).stdout
    return json.loads(out)


def root_attrs(lib_rs):
    """Inner attributes at the top of a crate root."""
    attrs = []
    for line in lib_rs.read_text().splitlines():
        s = line.strip()
        if s.startswith("#!["):
            attrs.append(s)
        elif s and not s.startswith("//"):
            break
    return attrs


def survey(repo):
    """Per-crate facts the planner needs."""
    meta = metadata(repo)
    root_manifest = tomlkit.parse((repo / "Cargo.toml").read_text())
    external = set(root_manifest.get("workspace", {}).get("metadata", {}).get("dejasu", {}).get("external-api", []))
    names = {p["name"] for p in meta["packages"]}
    crates = {}
    all_text = {}
    for p in meta["packages"]:
        d = Path(p["manifest_path"]).parent
        texts = {str(path): path.read_text(errors="replace") for _, path in rs_files(d)}
        all_text[p["name"]] = texts
        kinds = {k for t in p["targets"] for k in t["kind"]}
        lib = [t for t in p["targets"] if "lib" in t["kind"] or "rlib" in t["kind"]]
        manifest = tomlkit.parse((d / "Cargo.toml").read_text())
        reasons = []
        if "proc-macro" in kinds:
            reasons.append("proc-macro")
        if "custom-build" in kinds:
            reasons.append("build script")
        if "bin" in kinds:
            reasons.append("bin")
        if not lib:
            reasons.append("no lib")
        if p["features"]:
            reasons.append("features")
        if "lib" in manifest or p.get("links"):
            reasons.append("custom [lib] or links")
        if p["name"] in external:
            reasons.append("external api")
        extra = sorted(e.name for e in d.iterdir() if e.name not in STANDARD_ENTRIES and not e.name.startswith("LICENSE"))
        if extra:
            reasons.append("extra files " + ",".join(extra))
        src_text = "\n".join(t for path, t in texts.items() if "/src/" in path)
        all_crate_text = "\n".join(texts.values())
        if "macro_export" in src_text:
            reasons.append("macro_export")
        if re.search(r'(option_)?env!\(\s*"CARGO_', src_text) or "module_path!" in src_text:
            reasons.append("cargo env or module_path")
        lib_rs = Path(lib[0]["src_path"]) if lib else None
        if lib_rs is not None and lib_rs != d / "src" / "lib.rs":
            reasons.append("lib not at src/lib.rs")
        attrs = root_attrs(lib_rs) if lib_rs else []
        # A test that include!s the crate root compiles it inside another crate.
        lib_included = any(re.search(r'include!\(\s*"[^"]*src/lib\.rs"', t) for path, t in texts.items() if "/src/" not in path)
        if lib_included:
            reasons.append("tests include the crate root")
        crates[p["name"]] = {
            "dir": str(d.relative_to(repo)),
            "lines": src_lines(d),
            "reasons": reasons,
            "home_ok": not lib_included and bool(lib) and "proc-macro" not in kinds and "lib" not in manifest and lib_rs == d / "src" / "lib.rs",
            "unsafe": bool(re.search(r"\bunsafe\b", src_text)),
            "forbids_unsafe": any(re.match(r"#!\[(forbid|deny)\(.*unsafe_code", a) for a in attrs),
            "no_std": any(a.startswith("#![no_std") for a in attrs),
            "deps": sorted({x["name"] for x in p["dependencies"] if x["name"] in names and x["kind"] in (None, "build")}),
            "build_deps": sorted({x["name"] for x in p["dependencies"] if x["name"] in names and x["kind"] == "build"}),
            "dev_deps": sorted({x["name"] for x in p["dependencies"] if x["name"] in names and x["kind"] == "dev"}),
            "renamed": sorted({x["name"] for x in p["dependencies"] if x["name"] in names and x["rename"]}),
        }
    # Crates another crate reads by path (build scripts, include!, fixtures).
    path_ref = re.compile(r"(bald-[a-z0-9-]+)/")
    for owner, texts in all_text.items():
        for t in texts.values():
            for m in path_ref.finditer(t):
                n = m.group(1)
                if n in crates:
                    if "read by path" not in crates[n]["reasons"]:
                        crates[n]["reasons"].append("read by path")
    # A crate passed by name to a macro (`$m:ident`) cannot become a path.
    for owner, texts in all_text.items():
        for t in texts.values():
            for m in re.finditer(r"!\s*\(([^()]*)\)", t):
                for w in re.findall(r"\b(bald_[a-z0-9_]+)\b(?!\s*::)", m.group(1)):
                    n = w.replace("_", "-")
                    if n in crates and "named as a macro argument" not in crates[n]["reasons"]:
                        crates[n]["reasons"].append("named as a macro argument")
    for c in crates.values():
        for r in c["renamed"]:
            if "renamed by a dependent" not in crates[r]["reasons"]:
                crates[r]["reasons"].append("renamed by a dependent")
    return crates


class Groups:
    def __init__(self, crates):
        self.crates = crates
        self.root = {n: n for n in crates}  # crate -> group root
        self.parent = {}  # absorbed crate -> crate whose module holds it
        self.members = {n: {n} for n in crates}
        self.lines = {n: c["lines"] for n, c in crates.items()}
        self.unsafe = {n: c["unsafe"] for n, c in crates.items()}
        self.deps = {n: set(c["deps"]) for n, c in crates.items()}
        self.dev_deps = {n: set(c["dev_deps"]) for n, c in crates.items()}
        self.rdeps = {n: set() for n in crates}
        for n, ds in self.deps.items():
            for d in ds:
                self.rdeps[d].add(n)
        self.blocked = {n: bool(c["reasons"]) for n, c in crates.items()}

    def reaches(self, start, goal):
        seen, todo = set(), [start]
        while todo:
            g = todo.pop()
            if g == goal:
                return True
            if g not in seen:
                seen.add(g)
                todo.extend(self.deps[g])
        return False

    def can_merge(self, a, b, limit):
        """May group `a` become a module inside crate `b` (whose group root is root[b])?"""
        hb = self.root[b]
        if self.blocked[a] or not self.crates[hb]["home_ok"] or not self.crates[b]["home_ok"]:
            return False
        # A build script cannot depend on its own crate.
        if any(m in self.crates[x]["build_deps"] for x in self.members[hb] for m in self.members[a]):
            return False
        if self.lines[a] + self.lines[hb] > limit:
            return False
        if self.unsafe[a] and self.crates[hb]["forbids_unsafe"]:
            return False
        if self.crates[hb]["no_std"] and any(not self.crates[m]["no_std"] for m in self.members[a]):
            return False
        # Other dependents of `a` will depend on `hb`: `hb` must not reach them.
        if any(self.reaches(hb, o) for o in self.rdeps[a] if o != hb):
            return False
        # Crates that only test against `a` must not be upstream of `hb`.
        if any(o != hb and self.reaches(hb, o) for o in self.dev_deps_of(a)):
            return False
        return True

    def dev_deps_of(self, a):
        return {self.root[n] for n, ds in self.dev_deps.items() if a in ds}

    def merge(self, a, b):
        hb = self.root[b]
        self.parent[a] = b
        for m in self.members[a]:
            self.root[m] = hb
        self.members[hb] |= self.members.pop(a)
        self.lines[hb] += self.lines.pop(a)
        self.unsafe[hb] = self.unsafe[hb] or self.unsafe.pop(a)
        da = self.deps.pop(a)
        self.deps[hb] |= da
        self.deps[hb].discard(hb)
        self.deps[hb].discard(a)
        for d in da:
            self.rdeps[d].discard(a)
            if d != hb:
                self.rdeps[d].add(hb)
        for o in self.rdeps.pop(a):
            self.deps[o].discard(a)
            if o != hb:
                self.deps[o].add(hb)
                self.rdeps[hb].add(o)
        for o in list(self.rdeps[hb]):
            if o == hb:
                self.rdeps[hb].discard(o)
        for n, ds in self.dev_deps.items():
            if a in ds:
                ds.discard(a)
                ds.add(hb)
        self.dev_deps[hb] |= self.dev_deps.pop(a)
        self.dev_deps[hb] -= {hb}
        self.blocked[hb] = self.blocked[hb]
        del self.blocked[a]


def plan(repo, limit, mode):
    crates = survey(repo)
    g = Groups(crates)
    merges = []

    def absorb_pass():
        changed = True
        while changed:
            changed = False
            for a in sorted(list(g.rdeps), key=lambda n: (g.lines[n], n)):
                if a not in g.rdeps or len(g.rdeps[a]) != 1:
                    continue
                (b,) = g.rdeps[a]
                if g.can_merge(a, b, limit):
                    g.merge(a, b)
                    merges.append((a, b))
                    changed = True

    absorb_pass()
    if mode == "greedy":
        changed = True
        while changed:
            changed = False
            for a in sorted(list(g.rdeps), key=lambda n: (g.lines[n], n)):
                if a not in g.rdeps or not g.rdeps[a]:
                    continue
                for b in sorted(g.rdeps[a], key=lambda n: (g.lines[n], n)):
                    if g.can_merge(a, b, limit):
                        g.merge(a, b)
                        merges.append((a, b))
                        changed = True
                        break
            absorb_pass()
    skipped = {n: c["reasons"] for n, c in crates.items() if c["reasons"]}
    return {
        "limit": limit,
        "mode": mode,
        "crates_before": len(crates),
        "crates_after": len(g.members),
        "merges": merges,
        "skipped": skipped,
    }


# ---------------------------------------------------------------- apply


def module_path(crate, parent):
    path = []
    while crate in parent:
        path.append(ident(crate))
        crate = parent[crate]
    return crate, list(reversed(path))


def rewrite_rust(text, owner, kind, place):
    """Rewrite crate paths in one file of crate `owner`.

    `place[c] = (root, path)` for every crate. `kind` is "src" for the
    crate's own sources and anything else for tests, benches, examples and
    build scripts, which name the crate from outside.
    """
    owner_root, owner_path = place[owner]
    by_ident = BY_IDENT
    out = []
    i = 0
    n = len(text)
    for m in IDENT.finditer(text):
        s, e = m.span()
        word = m.group(1)
        prev = text[s - 1] if s else ""
        if prev and (prev.isalnum() or prev in "_$'\"#"):
            continue
        after = text[e:e + 2]
        before2 = text[max(0, s - 2):s]
        global_path = False
        if before2 == "::":
            before3 = text[s - 3] if s >= 3 else ""
            if before3 and (before3.isalnum() or before3 in "_>)"):
                continue
            global_path = True
        elif prev == "." and text[s - 2:s] != "..":
            continue
        if word in ("crate", "$crate"):
            if kind != "src" or not owner_path or after != "::" or global_path:
                continue
            repl = word + "::" + "::".join(owner_path)
            out.append(text[i:s])
            out.append(repl)
            i = e
            continue
        crate = by_ident.get(word)
        if crate is None:
            continue
        in_use = re.search(r"(\buse|\bextern crate)\s+$", text[max(0, s - 20):s]) or re.match(r"\s+as\s", text[e:e + 5])
        if after != "::" and not in_use:
            continue
        root, path = place[crate]
        if kind == "src" and root == owner_root:
            repl = "::".join(["crate"] + path)
            start = s - 2 if global_path else s
        elif path:
            repl = "::".join([ident(root)] + path)
            start = s
        else:
            continue
        out.append(text[i:start])
        out.append(repl)
        i = e
    out.append(text[i:])
    return "".join(out)


def split_root_attrs(text):
    """Split a crate root into (inner attributes to keep, crate-level ones, rest)."""
    lines = text.splitlines(keepends=True)
    keep, hoist, idx = [], [], 0
    while idx < len(lines):
        s = lines[idx].strip()
        if s.startswith("#!["):
            if CRATE_LEVEL_ONLY.match(s) or NO_STD_CFG_ATTR.match(s):
                pass
            elif FEATURE_CFG_ATTR.match(s):
                hoist.append(s)
            else:
                keep.append(lines[idx])
        elif s and (not s.startswith("//") or s.startswith("///")):
            break
        else:
            keep.append(lines[idx])
        idx += 1
    return "".join(keep), hoist, "".join(lines[idx:])


def merge_dep(table, key, spec):
    if key not in table:
        table[key] = spec
        return
    cur = table[key]
    if hasattr(cur, "get") and hasattr(spec, "get"):
        feats = list(cur.get("features", []))
        for f in spec.get("features", []):
            if f not in feats:
                feats.append(f)
        if feats:
            cur["features"] = feats


def dep_tables(doc):
    """Yield (target-or-None, table-name, table) for each dependency table."""
    for t in DEP_TABLES:
        if t in doc:
            yield None, t, doc[t]
    for cfg, body in doc.get("target", {}).items():
        for t in DEP_TABLES:
            if t in body:
                yield cfg, t, body[t]


def ensure_table(doc, cfg, name):
    if cfg is None:
        if name not in doc:
            doc[name] = tomlkit.table()
        return doc[name]
    if "target" not in doc:
        doc["target"] = tomlkit.table(is_super_table=True)
    if cfg not in doc["target"]:
        doc["target"][cfg] = tomlkit.table(is_super_table=True)
    if name not in doc["target"][cfg]:
        doc["target"][cfg][name] = tomlkit.table()
    return doc["target"][cfg][name]


def retarget_spec(spec, new_crate, wdeps):
    if hasattr(spec, "get") and "path" in spec:
        spec["path"] = f"../{new_crate}"
    elif hasattr(spec, "get") and spec.get("workspace") and new_crate not in wdeps:
        del spec["workspace"]
        spec["path"] = f"../{new_crate}"
    return spec


def apply(repo, plan_data):
    meta = metadata(repo)
    pkgs = {p["name"]: p for p in meta["packages"]}
    parent = {a: b for a, b in plan_data["merges"]}
    place = {c: module_path(c, parent) for c in pkgs}
    absorbed = [c for c in pkgs if c in parent]
    crate_dir = {c: Path(p["manifest_path"]).parent for c, p in pkgs.items()}
    BY_IDENT.update({ident(c): c for c in place})

    def new_location(path):
        """Where a file of the original tree ends up after the moves."""
        for c, d in crate_dir.items():
            if c in parent and d in path.parents:
                rel = path.relative_to(d)
                root, mod = place[c]
                if rel.parts[0] == "src":
                    inner = Path(*rel.parts[1:])
                    if inner == Path("lib.rs"):
                        inner = Path("mod.rs")
                    return crate_dir[root] / "src" / Path(*mod) / inner
                if rel.parts[0] in ("tests", "benches", "examples"):
                    return crate_dir[root] / f"{rel.parts[0]}_{ident(c)}" / Path(*rel.parts[1:])
        return path

    def fix_includes(text, path):
        def repl(m):
            rel = m.group(2)
            if rel.startswith("/"):
                return m.group(0)
            target = Path(os.path.normpath(path.parent / rel))
            new = os.path.relpath(new_location(target), new_location(path).parent)
            return f'{m.group(1)}"{new}"'
        return INCLUDE.sub(repl, text)

    # Files a crate's sources include! compile as part of those sources.
    included_by_src = set()
    for c, d in crate_dir.items():
        for kind, path in rs_files(d):
            if kind == "src":
                for m in INCLUDE.finditer(path.read_text()):
                    if not m.group(2).startswith("/"):
                        included_by_src.add(Path(os.path.normpath(path.parent / m.group(2))))

    # 1. Rewrite Rust sources in place, in their original crates.
    for c, d in crate_dir.items():
        for kind, path in rs_files(d):
            if path in included_by_src:
                kind = "src"
            text = path.read_text()
            new = rewrite_rust(text, c, kind, place)
            if INCLUDE.search(new):
                new = fix_includes(new, path)
            if new != text:
                path.write_text(new)

    # 2. Manifests: point dependencies at group roots; fold absorbed manifests into roots.
    wdeps_names = set(tomlkit.parse((repo / "Cargo.toml").read_text())["workspace"]["dependencies"].keys())
    docs = {c: tomlkit.parse((crate_dir[c] / "Cargo.toml").read_text()) for c in pkgs}
    for c, doc in docs.items():
        own_root = place[c][0]
        for cfg, tname, table in list(dep_tables(doc)):
            for key in list(table.keys()):
                if key not in place:
                    continue
                root = place[key][0]
                if root == key and root != own_root:
                    continue
                spec = table[key]
                del table[key]
                if root == own_root:
                    continue
                merge_dep(table, root, retarget_spec(spec, root, wdeps_names))
    extra_targets = {}
    for a in sorted(absorbed, key=lambda c: len(place[c][1])):
        root, path = place[a]
        rdoc = docs[root]
        for cfg, tname, table in list(dep_tables(docs[a])):
            if tname == "build-dependencies":
                continue
            dest = ensure_table(rdoc, cfg, tname)
            for key in list(table.keys()):
                if key == root:
                    continue
                merge_dep(dest, key, table[key])
        # Tests, benches and examples move beside the root crate's own.
        for t in pkgs[a]["targets"]:
            kind = t["kind"][0]
            if kind not in ("test", "bench", "example"):
                continue
            sub = {"test": "tests", "bench": "benches", "example": "examples"}[kind]
            rel = Path(t["src_path"]).relative_to(crate_dir[a] / sub)
            entry = {"name": f"{ident(a)}__{t['name']}", "path": f"{sub}_{ident(a)}/{rel}"}
            for decl in docs[a].get(kind, []):
                if decl.get("name") == t["name"]:
                    for k in ("harness", "required-features", "test", "bench", "doc"):
                        if k in decl:
                            entry[k] = decl[k]
            extra_targets.setdefault(root, []).append((kind, entry))
    # Normal deps win over dev duplicates; a crate never depends on itself.
    for root in {place[a][0] for a in absorbed}:
        rdoc = docs[root]
        normal = set()
        for cfg, tname, table in dep_tables(rdoc):
            if tname == "dependencies" and cfg is None:
                normal |= set(table.keys())
        for cfg, tname, table in list(dep_tables(rdoc)):
            for key in list(table.keys()):
                if key == root or (tname == "dev-dependencies" and cfg is None and key in normal):
                    del table[key]
        for kind, entry in extra_targets.get(root, []):
            if kind not in rdoc:
                rdoc[kind] = tomlkit.aot()
            t = tomlkit.table()
            for k, v in entry.items():
                t[k] = v
            rdoc[kind].append(t)
        # Keep [lints] last so tomlkit does not split tables.
    for c, doc in docs.items():
        if c not in parent:
            (crate_dir[c] / "Cargo.toml").write_text(tomlkit.dumps(doc))

    # 3. Move sources under their new homes, shallowest first.
    hoisted = {}
    for a in sorted(absorbed, key=lambda c: len(place[c][1])):
        root, path = place[a]
        dest = crate_dir[root] / "src" / Path(*path)
        if dest.exists():
            sys.exit(f"{dest} already exists")
        shutil.move(str(crate_dir[a] / "src"), str(dest))
        lib = dest / "lib.rs"
        keep, hoist, rest = split_root_attrs(lib.read_text())
        externs = EXTERN_CRATE.findall(rest)
        rest = EXTERN_CRATE.sub("", rest)
        h = hoisted.setdefault(root, [])
        h.extend(x for x in hoist + externs if x not in h)
        # `pub(crate)` now spans the whole merged crate.
        (dest / "mod.rs").write_text(keep + "#![allow(private_interfaces, private_bounds)]\n" + rest)
        lib.unlink()
        for sub in ("tests", "benches", "examples"):
            if (crate_dir[a] / sub).is_dir():
                shutil.move(str(crate_dir[a] / sub), str(crate_dir[root] / f"{sub}_{ident(a)}"))
    # Declare each absorbed module in its parent's root file.
    for a in sorted(absorbed):
        root, path = place[a]
        parent_file = crate_dir[root] / "src" / Path(*path[:-1]) / ("mod.rs" if path[:-1] else "lib.rs")
        with parent_file.open("a") as f:
            f.write(f"\npub mod {path[-1]};\n")
    for root, lines in hoisted.items():
        lib = crate_dir[root] / "src" / "lib.rs"
        text = lib.read_text()
        attrs = [x for x in lines if x.startswith("#![")]
        externs = [x for x in lines if not x.startswith("#![")]
        keep, _, rest = split_root_attrs(text)
        # Re-split without dropping the root's own crate-level attributes.
        head_len = len(text) - len(rest)
        head = text[:head_len]
        lib.write_text(head + "".join(a + "\n" for a in attrs if a not in head) + "".join(e + "\n" for e in externs if e not in text) + rest)
    for a in absorbed:
        shutil.rmtree(crate_dir[a])

    # 4. Workspace dependency table.
    rpath = repo / "Cargo.toml"
    rdoc = tomlkit.parse(rpath.read_text())
    wdeps = rdoc["workspace"]["dependencies"]
    for a in absorbed:
        if a in wdeps:
            del wdeps[a]
    rpath.write_text(tomlkit.dumps(rdoc))
    (repo / ".crate-merge-map.json").write_text(json.dumps(
        {a: {"root": place[a][0], "module": "::".join([ident(place[a][0])] + place[a][1])} for a in absorbed},
        indent=1, sort_keys=True))
    print(f"applied {len(absorbed)} merges; {len(pkgs) - len(absorbed)} crates remain")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("plan")
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--limit", type=int, required=True)
    p.add_argument("--mode", choices=["absorb-only", "greedy"], default="absorb-only")
    p.add_argument("--out", type=Path, required=True)
    a = sub.add_parser("apply")
    a.add_argument("--repo", type=Path, required=True)
    a.add_argument("--plan", type=Path, required=True)
    args = ap.parse_args()
    repo = args.repo.resolve()
    if args.cmd == "plan":
        data = plan(repo, args.limit, args.mode)
        args.out.write_text(json.dumps(data, indent=1))
        print(f"{data['mode']} {data['limit']}: {data['crates_before']} -> {data['crates_after']} crates, "
              f"{len(data['merges'])} merges, {len(data['skipped'])} crates not absorbable")
    else:
        apply(repo, json.loads(args.plan.read_text()))


if __name__ == "__main__":
    main()
