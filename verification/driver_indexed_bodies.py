"""python3 verification/driver_indexed_bodies.py PATH_TO_BUILT_AENEAS_FORK

Extract materialize_pre_indexed in both catalog modes. Only the resolver's
Lazy arm needs a projection: Result::map over the nested mutable borrow of
parse_object_prehashed cannot be translated. Stop there and in its otherwise
untranslatable archive-origin closure. Aeneas lowers the stops to fail panic,
so a successful proof must avoid them. No branch is redirected to success.
Keep the original iterator loop, any, both dispatch edges, the resolver's
Eager arm, the sequential adapter, the constructor and the return.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

from proof_mir import ROOT, check

CAT = runpy.run_path(str(ROOT / "scripts/check-crates-aeneas.py"))
NAME = "input-materialize"
ENTRY = "DriverIndexedBodies"
SPEC = {
    "roots": ["crate::materialize_pre_indexed"],
    "include": ["bald_input_types::_", "bald_input_origin::Origin", "bald_elf_abi::_",
                "bald_elf_types::_", "bald_id::_", "bald_input_relocations::RelaTables",
                "bald_reloc_records::_", "bald_par::ParIteratorExt::map_par"],
    "opaque": ["bald_input_relocations::lazy::LazyRelocations", "crate::PreParsed",
               "crate::_::take", "crate::with_archive_origin", "bald_input_types::MemberUnit"],
}
MODELS = {
    "anyhow.Error": "Unit",
    "bald_input_facts.member.MemberSymbols": "Unit",
    "bald_input_storage.par_collect_ok": "fail",
    "with_archive_origin": "fail",
    "PreParsed.take": "fail",
    "core.iter.traits.iterator.Iterator.unzip.default":
        "DriverIndexedBodiesStd.unzip IteratorSelfPairInst defaultDefaultInst collectExtendInst "
        "defaultDefaultInst1 collectExtendInst1 IteratorInst",
    "core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter":
        "DriverIndexedBodiesStd.collectResult itertraitscollectFromIteratorInst "
        "itertraitscollectIntoIteratorIResultClause1_IntoIterInst",
}
AUDIT = {
    ENTRY + "Collect": ["unzip_vec", "collect_vec"],
    ENTRY + "Loop": ["eager_loop", "no_lazy"],
    ENTRY: ["construct", "sequential", "indexed", "all_eager"],
}


def stop(block):
    # Leave the tail in the file: Charon shares serialized nodes across
    # definitions. Only replace the initial StorageLive, before any effect.
    first = block["statements"][0]
    check(list(first["kind"]) == ["StorageLive"], first)
    first["kind"] = "UndefinedBehavior"


def project(path):
    data = json.loads(path.read_text())
    crate = data["translated"]
    check(crate["crate_name"] == "bald_input_materialize", "unexpected crate")
    types = [d["Ok"] for d in crate["type_decls"] if d and "Ok" in d]
    functions = [d["Ok"] for d in crate["fun_decls"] if d and "Ok" in d and isinstance(d["Ok"]["body"], dict)]

    def name(d):
        return d["item_meta"]["name"].get("Value", [None, {}])[1]

    def method(d, label):
        return name(d).get("elem") == {"Ident": [label, 0]}

    def body(d):
        return d["body"]["Structured"]["body"]

    work, = [d for d in types if method(d, "Work")]
    parent_id, parent = name(work)["parent"]["Value"]
    check(parent["elem"] == {"Ident": ["materialize_pre_indexed", 0]}, parent)
    check([(v["id"], v["name"]) for v in work["kind"]["Enum"]] == [(0, "Eager"), (1, "Lazy")], "Work")
    resolve, = [d for d in types if name(d).get("parent") == {"Deduplicated": parent_id}
                and name(d)["elem"] == {"Builtin": ["Closure", 0]}]
    nested, = [d for d in types if name(d).get("parent") == {"Deduplicated": resolve["item_meta"]["name"]["Value"][0]}
               and name(d)["elem"] == {"Builtin": ["Closure", 1]}]

    def closure(ty, label):
        result, = [d for d in functions if method(d, label) and d["item_meta"]["span"] == ty["item_meta"]["span"]]
        return body(result)

    switch, = [s["kind"]["Switch"] for s in closure(resolve, "call")["statements"]
               if "Switch" in s["kind"]]
    branches = switch["data"]
    check(branches["fallback"] is None and "Discriminant" in branches["scrutinee"], "resolve match")
    cases = []
    for value, target in branches["branches"]:
        ty, variant = value["Value"][1]["kind"]["Discriminant"]
        cases.append((ty["id"], variant, target))
    check(cases == [(work["def_id"], 0, 0), (work["def_id"], 1, 1)], cases)
    stop(switch["branches"][1])
    stop(closure(nested, "call_once"))
    path.write_text(json.dumps(data))


def translate(mode, folder, tree=None):
    mode.extract(NAME, SPEC, folder, tree)
    project(folder / "input_materialize.llbc")
    path = mode.generate(NAME, SPEC, folder)
    # Distinct namespace from the full materialize_one extraction.
    text = path.read_text().replace("public import Aeneas\n", "public import Aeneas\npublic import DriverIndexedBodiesStd\n")
    text = text.replace("namespace bald_input_materialize", "namespace indexed_rust").replace(
        "end bald_input_materialize", "end indexed_rust")
    check(text.count("fail panic") == 2 and "Work.Lazy _ => fail panic" in text, "missing Lazy stops")
    path.write_text(text)
    CAT["bind_parallel"](path)
    CAT["SharedTypes"]().take(path, MODELS)
    CAT["bind_foreign"](path, ["bald_dynamic.SharedObject", "bald_input_types.MemberUnit", "PreParsed"], [], True)
    CAT["bind_models"](path, MODELS)
    check(not CAT["FORBIDDEN"].search(path.read_text()), "unbound external or unchecked reduction")
    path.rename(folder / f"{ENTRY}Rust.lean")


def compile_module(tools, lib, folder, module, reject=None, guard=""):
    file = f"{module}.lean"
    if not (folder / file).exists():
        source = (CAT["SRC"] / file).read_text()
        (folder / file).write_text(source + guard)
    env = dict(os.environ, LEAN_PATH=f"{folder}:{lib}:{tools['libs']}")
    run = subprocess.run([tools["lean"], "-DwarningAsError=true", "-o", f"{module}.olean", file],
                         cwd=folder, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        check(run.returncode == 1 and f"{file}:" in run.stdout and
              re.search(rf"^'DriverIndexedBodies\.{reject}' depends on axioms: \[.*\bsorryAx\b", run.stdout, re.M),
              f"expected loss of {reject}\n{run.stdout}")
        return
    check(run.returncode == 0, run.stdout)
    for theorem in AUDIT.get(module, []):
        report, = re.findall(rf"^'[\w.]+\.{theorem}' (.*)$", run.stdout, re.M)
        check(CAT["AXIOMS"].fullmatch(report), report)
        print(module, theorem, report, flush=True)


# Check both a repeated all-live input and a gap in the original enumeration.
CLEAN = "(some ([0,1,2],[7,9,7],0,[]), some ([0,2],[7,7],0,[]))"
EDITS = [
    ("eager_loop", "if !keep {", "if keep {", "(some ([],[],0,[]), some ([1],[9],0,[]))"),
    ("no_lazy", "matches!(work, Work::Lazy(_))", "matches!(work, Work::Eager(_))", "(none,none)"),
    ("sequential", "Ok((i, obj))", "Ok((0usize, obj))",
     "(some ([0,0,0],[7,9,7],0,[]), some ([0,0],[7,7],0,[]))"),
    ("construct", "Self { files, dsos, file_indices, dso_indices }",
     "Self { files, dsos, file_indices: dso_indices, dso_indices: file_indices }",
     "(some ([],[7,9,7],0,[0,1,2]), some ([],[7,7],0,[0,2]))"),
]


def verify(tools, root, checks):
    mode = CAT["Mode"](checks, tools, root, root)
    lib = mode.shared.modules

    def run(folder, expected, tree=None, reject=None):
        translate(mode, folder, tree)
        compile_module(tools, lib, folder, ENTRY + "Rust")
        guard = f"\n#guard {ENTRY}Controls.results == {expected}\n"
        if reject:
            guard += f"#guard {ENTRY}Controls.results != {CLEAN}\n"
        compile_module(tools, lib, folder, ENTRY + "Controls", guard=guard)
        for module in [ENTRY + "Loop", ENTRY]:
            if reject in AUDIT[module]:
                compile_module(tools, lib, folder, module, reject)
                print(f"overflow={checks} rejected {reject}, observed {expected}", flush=True)
                return
            compile_module(tools, lib, folder, module)

    run(mode.out / "clean", CLEAN)
    print(f"overflow={checks} proved {ENTRY}, observed {CLEAN}", flush=True)
    for theorem, before, after, expected in EDITS:
        folder = mode.out / theorem
        tree = folder / "tree"
        crate = Path("crates/bald-input-materialize")
        shutil.copytree(ROOT / crate, tree / crate)
        path = tree / crate / "src/lib.rs"
        source = path.read_text()
        start = source.index("impl<'link> MaterializedInputs")
        end = source.index("pub fn materialize_selected_raw", start)
        check(source[start:end].count(before) == 1, before)
        path.write_text(source[:start] + source[start:end].replace(before, after) + source[end:])
        run(folder, expected, tree, theorem)


def main():
    fork, = sys.argv[1:]
    tools = CAT["tools"](Path(fork))
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        lib = root / "modules"
        lib.mkdir()
        subprocess.run([sys.executable, ROOT / "scripts/compile-lean.py", "--deps", "LinkRoutes"],
                       cwd=ROOT / "verification", env=dict(os.environ, LEAN_PATH=str(lib)), check=True)
        for module in ["SharedTypes", "ParModel", "Straight", "IteratorStream",
                       "DriverProductionMaterializeRoutes", "DriverProductionMaterializeZip",
                       ENTRY + "Std", ENTRY + "Collect"]:
            compile_module(tools, lib, lib, module)
        with ThreadPoolExecutor(2) as pool:
            list(pool.map(lambda checks: verify(tools, root, checks), (True, False)))


if __name__ == "__main__":
    main()
