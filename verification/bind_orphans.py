"""Check the local duplicate projection of resolve-run's development MIR.

The trusted lowering below is specific to this loop and pinned rustc. Keep
the Lean text reviewable. Reconstruct it on each run, rejecting changes in
the reviewed surrounding blocks (including additional writes or exits).
No compiled objects or MIR belong in the tree.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import check, emit_mir

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def constant(crate, name):
    source = (ROOT / "crates" / crate / "src/lib.rs").read_text()
    values = re.findall(rf"^pub const {name}: u8 = (\d+);$", source, re.M)
    check(len(values) == 1, name)
    return values[0]


def lower(mir):
    body = mir.split("\nfn check(", 1)[1].split("\n}", 1)[0]
    blocks = {int(n): " ".join(s.split()) for n, s in
              re.findall(r"    bb(\d+): \{\n(.*?)\n    \}", body, re.S)}

    def reviewed(start, stop, digest, *operations):
        region = "\n".join(blocks[i] for i in range(start, stop))
        for op in operations:
            check(op in region, op)
        check(hashlib.sha256(region.encode()).hexdigest() == digest,
              f"review the lowering of bb{start}..bb{stop - 1}")

    # Empty map, for over _3 until None, _24/_25 = file/symbol.
    # Follow only the successful slice and subtraction assertions.
    reviewed(0, 15, "9d9dad77199714549f125185d9532da8e51c601b0a7ef402b9121522e6d3302b",
             "_8 = copy (_7.0: bool)", "_16 = <HashMap", ">::default()", "into_iter(copy _3)",
             ">::next(copy _20)", "[0: bb8, 1: bb7, otherwise: bb6]", "_29 = &(*_2)[_24]",
             "_36 = copy ((*_113).18: usize)", "_37 = SubWithOverflow(copy _25, copy _36)",
             "_35 = move (_37.0: usize)", "_115 = no_retag copy (*_4)[_24]",
             "_32 = copy (*_115)[_35]", "_42 = GlobalId::index(copy _32)")
    # Both lld paths reach bb26. The sole store changes variant 2
    # (LinkerDefined) to WeakUndef, leaving the Section projection alone.
    reviewed(15, 26, "6c31cfc8486e928540d0b887f6be32da450da364f2d2a3c0e15cef5a1e024966",
             "_41 = &mut (*_5)[_42]", "[2: bb22, otherwise: bb21]", "_62 = WeakUndef",
             "((*_41).2: bald_resolve_types::Definition) = move _62")
    check(blocks[60] == "goto -> bb20;", "image bound join")
    reviewed(27, 29, "e39fa237da72fd245caba4ebe4bff95671cf073381af99873a5363f8faeec52c",
             "_65 = &(*_119)[_25]", "_64 = bald_elf_abi::Sym::binding(move _65)")
    reviewed(32, 35, "06f5f5bc54f770331f16bc35ec0330b12326ccbee80a4ff0cb9a14607793e4fb",
             "FileId::index(move _76)", "SymbolId::index(move _78)",
             "_74 = (move _75, move _77)", "Some(move _74); goto -> bb36")
    reviewed(37, 54, "eabc3eda9f1a9614dc7f2044584115e7443043eda455ba8cd53111dd64f57166",
             "_96 = (copy _82, copy _83)", "_100 = (copy _24, copy _25)",
             "_110 = Duplicate", "_109 = ResolveError::new(move _110, copy _89)",
             "Vec::<ResolveError>::push(copy _6, move _109)", "drop(_84) -> [return: bb4,")

    def branch(n, test):
        match = re.fullmatch(re.escape(test) + r" -> \[0: bb(\d+), otherwise: bb(\d+)\];", blocks[n])
        check(match, f"unexpected test in bb{n}")
        return tuple(map(int, match.groups()))

    # Translate the two exits to the head of the loop and the choice of
    # previous. A change in branch direction must change or reject the term.
    binding, allowed = branch(26, "switchInt(copy _8)")
    check(binding == 27 and allowed == 4, "allow_multiple")
    section, weak = branch(29, "_63 = Eq(move _64, const bald_elf_types::STB_WEAK); switchInt(move _63)")
    check(weak == 4, "weak continue")
    rank, other = branch(section, "_70 = discriminant(((*_41).2: bald_resolve_types::Definition)); "
                         "switchInt(move _70)")
    low, strong = branch(rank, "_71 = copy ((((*_41).2: bald_resolve_types::Definition) as Section).0: "
                         "bald_input_types::InputSymbolId); _73 = copy ((*_41).3: u8); "
                         "_72 = Eq(move _73, const bald_resolve_types::RANK_STRONG); switchInt(move _72)")
    check(blocks[35] == "_79 = &mut _16; _80 = (copy _24, copy _25); _69 = HashMap::<GlobalId, "
          "(usize, usize), FxBuildHasher>::insert(move _79, copy _32, move _80) -> [return: bb61, unwind: bb57];"
          and blocks[61] == "goto -> bb36;", "replace previous")
    previous = {32: "(some kept, s)", 35: "insert s id p"}
    check(blocks[36] == "_81 = discriminant(_69); switchInt(move _81) -> "
          "[1: bb37, 0: bb4, otherwise: bb6];", "push only for Some")
    return f"""def globalId (t : Tables) (p : Site) :=
  t.fileGlobals p.file (p.sym - t.firstGlobal p.file)

def step (t : Tables) (allow : Bool) (s : State) (p : Site) : State :=
  let id := globalId t p
  if allow then s
  else if t.binding p = {constant("bald-elf-types", "STB_WEAK")} then s
  else
    let result := match t.sectionDef id with
      | some kept => if t.rank id = {constant("bald-resolve-types", "RANK_STRONG")} then {previous[strong]} else {previous[low]}
      | none => {previous[other]}
    match result.1 with
    | none => result.2
    | some old => push result.2 (.duplicate id old p)

def check (t : Tables) (allow : Bool) (errors : List Error) (xs : List Site) :=
  xs.foldl (step t allow) (initial errors)
"""


def run(tmp):
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], cwd=ROOT, check=True)
    path = tmp / "run.mir"
    emit_mir("bald-resolve-run", path)
    mir = path.read_text()
    source = (HERE / "BindOrphans.lean").read_text()
    expected = source.split("-- BEGIN MIR\n")[1].split("-- END MIR")[0]
    check(lower(mir) == expected, "BindOrphans disagrees with resolve-run")
    for before, after in [
        ("0: bb27, otherwise: bb4", "0: bb4, otherwise: bb27"),
        ("0: bb35, otherwise: bb32", "0: bb32, otherwise: bb35"),
        ("insert(move _79, copy _32", "insert(move _79, copy _42"),
        ("_96 = (copy _82, copy _83)", "_96 = (copy _24, copy _25)"),
        ("_110 = Duplicate;", "_110 = Undefined;"),
    ]:
        check(before in mir, before)
        try:
            altered = lower(mir.replace(before, after))
        except ValueError:
            continue
        check(altered != expected, f"missed mutation: {before}")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for module in ["BindOrphans", "BindOrphansControls"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", tmp / f"{module}.olean",
                        f"{module}.lean"], cwd=HERE, env=env, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        run(Path(work))
