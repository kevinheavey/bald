"""Check scan and synthetic writer control flow, or replay real links."""
import argparse
from copy import deepcopy
from pathlib import Path
import re
import tempfile

import dyn_backend as mir
from relr_encode_mir import check

HERE = Path(__file__).resolve().parent
METHODS = {
    "reloc-scan-loop": "scan_sections scan_relocations direct_ifunc_word note_consumed",
    "reloc-scan-dispatch": "scan_file",
    "output-dyn-relocs": "write_imports_and_ifuncs write_ifunc_records",
}
PINS = {
    "scan_sections": "71236e0927c41b836aa5fb3c",
    "scan_relocations": "2e65e6fd9667a95d34ea1436",
    "direct_ifunc_word": "286495ebfa27db476cf99af8",
    "note_consumed": "42e6a6d5d3eafd95bf93a049",
    "scan_file": "f177b80e4a766a2ab3244898",
    "write_imports_and_ifuncs": "ab1e344da97a3216407f8060",
    "write_ifunc_records": "34921b4f905b689e16757be8",
}


def load(tmp, build):
    old = mir.SPECS
    try:
        mir.SPECS = METHODS
        return mir.load(tmp, build)[0]
    finally:
        mir.SPECS = old


def got_rules():
    parts = ["def gotCode : Arch → Nat"]
    specs = [
        ("X86_64","types","R_X86_64_GOT64"), ("X86","types","R_386_GOT32"),
        ("Aarch64 Aarch64Be","types","R_AARCH64_GOTPCREL32"),
        ("Arm ArmBe","arm","R_ARM_GOT_BREL"),
        ("Riscv32 Riscv32Be Riscv64 Riscv64Be","types","R_RISCV_GOT32_PCREL"),
        ("Sh4 Sh4Be","sh4","R_SH_GOT32"), ("S390x","s390x","R_390_GOT64"),
        ("LoongArch32 LoongArch64","loongarch","R_LARCH_GOT_PC_HI20"),
        ("Ppc64 Ppc64Be Ppc64V1","ppc64","R_PPC64_GOT16_LO"),
        ("Ppc32","ppc32","R_PPC_GOT16_LO"), ("Sparc64","sparc64","R_SPARC_GOT10"),
        ("M68k","m68k","R_68K_GOT32O")]
    for targets, crate, name in specs:
        v = mir.const("bald_elf_"+crate+"::"+name)
        pat = " | ".join("."+a for a in targets.split())
        parts.append(f"  | {pat} => {v}")
    types = (mir.ROOT / "crates/bald-elf-types/src/lib.rs").read_text()
    branches = types.split("pub const fn got_reserved(self) -> u64 {")[1].split("match self {")[1].split("}")[0]
    parts.append("\ndef reserved : Arch → Nat")
    for line in branches.split(","):
        if line.strip():
            group, value = line.strip().split(" => ")
            if group.startswith("_ if "):
                # Expand the disjunction of architecture predicates from
                # their Rust definitions while preserving match-arm order.
                patterns = []
                for term in group.removeprefix("_ if ").split(" || "):
                    name = re.fullmatch(r"self\.(is_\w+)\(\)", term)[1]
                    family = re.search(rf"fn {name}\(self\) -> bool \{{\s*matches!\(self, "
                                       r"(Arch::\w+(?:\s*\|\s*Arch::\w+)*)\)\s*\}", types)
                    check(family is not None, f"unsupported architecture predicate {name}")
                    patterns.append(family[1])
                group = " | ".join(patterns)
            parts.append("  | " + " ".join(group.replace("Arch::",".").split()) + " => "+str(int(value)))
    inputs = (mir.ROOT / "crates/bald-layout-dyn-inputs/src/inputs.rs").read_text()
    branches = inputs.split("let reserved = match () {")[1].split("}")[0]
    parts.append("\ndef reserve (a : Arch) (lld : Bool) := ")
    families = {"arm": "[.Arm,.ArmBe]", "loongarch": "[.LoongArch32,.LoongArch64]",
                "aarch64": "[.Aarch64,.Aarch64Be]"}
    for flavor,family,count in re.findall(r"_ if (!?lld) && arch.is_(\w+)\(\) => (\d+),",branches):
        parts.append(f"  if {flavor} && {families[family]}.contains a then {count} else")
    parts.append("  reserved a")
    return "\n".join(parts).replace(":= \n",":=\n")


def branch(graph, head, tests, ends):
    """Follow normal switch arms including MIR's materialized Boolean joins."""
    def walk(pc, env):
        if pc in ends:
            return ends[pc]
        block = graph[pc]
        edge = block[-1]
        local = env.copy()
        for line in block[:-1]:
            if m := re.fullmatch(r"(_\d+) = const (true|false)", line):
                local[m[1]] = m[2]
        step = lambda dest: walk(int(dest), local)
        if not edge.startswith("switchInt"):
            return step(re.search(r"(?:goto -> |return: |success: )bb(\d+)", edge)[1])
        cases = dict(re.findall(r"(\w+): bb(\d+)", edge))
        cond = tests[pc]
        if cond is None:
            cond = local[re.search(r"switchInt\(move (_\d+)\)", edge)[1]]
        if cond == "machine":
            expr = step(cases.pop("otherwise"))
            for dest in dict.fromkeys(cases.values()):
                members = [k for k in cases if cases[k] == dest]
                expr = mir.choose(mir.subset("machine", members), step(dest), expr)
            return expr
        if isinstance(cond, tuple):
            labels, value = cond
            default = cases.pop("otherwise")
            check(set(cases) == set(labels.split()) and len(set(cases.values())) == 1,
                  f"unexpected grouped case at bb{pc}")
            return mir.choose(value, step(next(iter(cases.values()))), step(default))
        if "0" not in cases:
            raise ValueError(edge)
        return mir.choose(cond, step(cases.get("1", cases["otherwise"])), step(cases["0"]))

    return walk(head, {})


def generate(gs):
    parts = ["-- Normal MIR paths generated by dyn_scan.py.", "import DynLink", "",
             "namespace Relr.Dynamic.Scan.Mir", "open Wire", ""]
    graph = gs["scan_file"]
    parts.append("def scanner : Arch → String")
    for idx, dest in re.findall(r"(\d+): bb(\d+)", graph[0][-1]):
        callee = re.search(r"\bscan_file_(\w+(?:::<\w+>)?)\(", graph[int(dest)][-1])[1]
        parts.append(f'  | .{mir.ARCHES[int(idx)]} => "{callee}"')
    parts.append("\n" + got_rules())
    observed = []
    def project(name, params, fn, head, tests, ends, args=""):
        observed.extend((fn, pc) for pc in tests)
        term = branch(gs[fn], head, tests, ends)
        parts.append(f"\ndef {name} {args}({params} : Bool) :=\n  {term}")

    project("sectionRoute", "dropped merged eh debug alloc", "scan_sections", 10,
            {10:"dropped",12:"merged",14:"eh",21:"debug",22:"alloc"}, {5:"0",15:"1",23:"2"})
    s = "scan_relocations"
    project("bad", "loose outside", s, 6, {6:"loose",8:"outside"}, {9:"true",17:"false"})
    project("remember", "debug alloc absolute", s, 24, {24:"debug",26:"alloc",28:"absolute"},
            {29:"true",31:"false"})
    project("collect", "enabled hook direct ppc64 v2 strict absolute globalIfunc", s, 33,
            {33:"enabled",37:"hook",38:("3 62 40 243","direct"),41:None,42:"ppc64",43:"v2",45:"strict",
             47:"absolute",50:"globalIfunc"}, {51:"true",127:"false"})
    project("push", "anywhere alloc target lld pic absolute directWord", s, 54,
            {54:"anywhere",55:"alloc",59:"target",60:"alloc",61:"lld",62:"pic",
             64:"absolute",67:"false",68:"directWord"}, {70:"true",127:"false",69:"false"})
    project("direct", "nonzero v2 preemptible wordZero", "direct_ifunc_word", 0,
            {0:"nonzero",2:"machine",6:"v2",11:"false"},
            {1:"false",3:"false",7:"true",8:"true",9:"preemptible",14:"false",18:"wordZero"}, "(machine : Nat) ")
    project("note", "global dynamic", "note_consumed", 8, {8:"global",11:"dynamic"},
            {2:"false",12:"true"})
    i = "write_imports_and_ifuncs"
    project("importRoute", "slot addends auth", i, 8, {8:"slot",14:"addends",18:"auth"},
            {2:"0",10:"1",19:"2"})
    project("special", "addr valid global imported", i, 37,
            {37:("1","addr"),41:None,43:"valid",44:"(!global)",46:"imported"},
            {35:"false",47:"true"})
    f = "write_ifunc_records"
    project("descriptors", "empty allocated", f, 1, {1:"empty",3:"allocated"}, {4:"true",22:"false"})
    project("extra", "v1 ppc32 empty", f, 23, {23:"v1",25:"ppc32",27:"empty"},
            {28:"true",64:"false"})
    project("gotResolver", "addr zero resolver global loader imported", f, 36,
            {36:"addr",37:"(!zero)",39:"resolver",40:"(!global)",44:"(loader && imported)",46:None},
            {32:"false",47:"true"})
    parts.append("\nend Relr.Dynamic.Scan.Mir\n")
    return "\n".join(parts), observed


def check_mir(tmp):
    gs = load(tmp, True)
    for name, g in gs.items():
        check(mir.digest(g) == PINS[name], f"{name} MIR drift")
    text, observations = generate(gs)
    check(text == (HERE / "DynScanMir.lean").read_text(), "changed MIR projection")
    count = 0
    for name, pc in observations:
        g = deepcopy(gs)
        term = g[name][pc][-1]
        x, y, *_ = dict.fromkeys(re.findall(r"bb\d+", term))
        g[name][pc][-1] = re.sub(r"bb\d+", lambda m: {x:y,y:x}.get(m[0],m[0]), term)
        changed, _ = generate(g)
        check(text != changed, f"unchanged branch {name} {pc}")
        count += 1
    print(f"Scan and synthetic producer MIR: {len(gs)} graphs and {count} changed branches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    opt = parser.add_mutually_exclusive_group(required=True)
    opt.add_argument("--check", action="store_true")
    opt.add_argument("--linker", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        if args.check:
            check_mir(Path(d))
        else:
            from dyn_scan_native import replay
            replay(args.linker.resolve(), Path(d))
