"""Project the replace-plan allocation handoff and the ordered room and cursor decisions."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from link_dispatch import body, digest

HERE = Path(__file__).resolve().parent
CRATES = HERE.parent / "crates"
TARGET = HERE / "LinkAllocationMir.lean"

# Bind the MIR callback identities by the same implementation as their caller.
def extract(spans, plan, arithmetic):
    result = {}
    for label, marker in {
        "cursor": "::take(_1: &mut cursor::Cursor",
        "advance": "::take_aligned(_1: &mut cursor::Cursor",
        "cmp": "::cmp(_1: &Room",
        "new": "-> Option<Room>",
        "place": "::place(_1: Room",
        "split": "::split(_1: Room",
        "insert": "::give(_1: &mut FreeRooms",
        "search": "::take(_1: &mut FreeRooms",
        "ownGive": "::give(_1: &mut Own",
        "ownTake": "::take(_1: &mut Own",
    }.items():
        signature, = (s for s in spans.splitlines() if s.startswith("fn ") and marker in s)
        name = signature.split("(", 1)[0][3:]
        result[label] = body(spans, name)
        for n in range({"search": 2, "insert": 1, "ownTake": 1}.get(label, 0)):
            name += "::{closure#0}"
            result[f"{label}{n}"] = body(spans, name)
    for name in ("next_block", "padding_needed", "block_offset"):
        result[name] = body(spans, name)
    # Const functions also have CTFE copies. Select the ordinary MIR.
    arithmetic = re.sub(r"^// MIR FOR CTFE\nfn .*?^\}", "", arithmetic, flags=re.S | re.M)
    for name in ("new", "align_down", "checked_align_up"):
        fn, = re.findall(r"^fn (.*>::" + name + r")\(", arithmetic, re.M)
        result["pow2_" + name] = body(arithmetic, fn)
    result["pow2"] = body(arithmetic, "checked_align_up_pow2")
    graph = body(plan, "lay_out")
    blocks = dict(re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", graph, re.M | re.S))
    # Begin after the area and kind selection, stop at the reused-range recording.
    result["handoff"] = "".join(f"bb{i}: {blocks[str(i)]}" for i in [*range(213, 227), 374, 375])
    return result


TEMPLATES = {
    "cursor": "73f06bcba0d5537bd3f391cfb5d5b34637508e9f4e185896af614725d9a6ad13",
    "advance": "a2040c9530505582267f5d9c5524a809bd926da4d25b7a990453ee5a7b3376b3",
    "cmp": "75bc69e6f1e2fbcc064d010be5f3d089a0f917410076b1fb9f4a60f3b3fc86c5",
    "new": "20a73161410a39bc428c52d4c5e0f327714ea63591c6cc7ca7d95ba9f224bdca",
    "place": "36f87f0d2e4b2eba117a3cb804582d24b143cc748d3f3dd9d1eb49fbb26be565",
    "split": "abf35597b08cdd6bdc790efb422cb5841fb0335648a77a2532d218339bd7b5b0",
    "insert": "14cf73554e5cbe65dcb4279ed08ea95bb7012cc06806c3af708f964fe30d6561",
    "insert0": "d3f8df18378d001bc00bcee9c26ece18f4a3ee80731a37cfa4b160700b2fab36",
    "search": "c4345b7295d8096e6309ec0485ae072f8b65d485ab2a84429ed70f3b75158252",
    "search0": "347a6cba3cacf25d567475ff0a13c3dcf24be26b0f99f47130aeff9f1e275374",
    "search1": "cb9dc217a5416f2787f89c1445134c635e3ae17bc09e1ac9689b57c7eff52fd7",
    "ownGive": "66b59cb4b5954e7e74c6d02d29bcdb9d99c80216ad702ecc94ac810193771e0a",
    "ownTake": "250c2ce582e00475d47558734835d533ae53d95c28a92f3e2d78312d278bb871",
    "ownTake0": "fdc740ff871e4c8129076c6ad26e4ab70b39daf1ad89b7dbc6f5ada60efe3e21",
    "block_offset": "3b1b83878565f2c85fb99c29a5a769ffdc3e5e81272ed76d7ddafb13dad30765",
    "next_block": "dc02387415bab11dce0839248df02c9947a4d39914703b767549afcdcdb123fe",
    "padding_needed": "814c6a8616170cba3d9750d74164cbaec501e2bc00d3234a6841ca61e4a0a44a",
    "pow2_new": "7a66e2d763937b56013e30ee485d623bd5fc063a5f15ffd229673fa3a140cd02",
    "pow2_align_down": "48816ca5a9b26753eafe7619563a787a20aa011dad1cd166fb4a096fa33d12bb",
    "pow2_checked_align_up": "3a4e2b9acf334a0cbdfa9fe59710317d288d40bed53a56e65ce7fd26673ff090",
    "pow2": "d6bfdfc26ac913d5c8b3ef72728a4823ffdd9b7c54151211bf6635652a271ddf",
    "handoff": "5928785bed5db9cf516039a22f4e419bbe0b13b57ccc27ab82ee0e9ce879d716",
}


def emit(graphs):
    slots = {
        "limit": ("search", r"::take\(move _24, const (\d+)_usize"),
        "sliver": ("search", r"_42 = \w+\(move _43, const (\d+)_u64"),
        "tail": ("search", r"_42 = (\w+)\(move _43,"),
        "invalidation": ("insert0", r"_0 = (\w+)\(move _4, copy _3\)"),
        "tooSmall": ("place", r"_4 = (\w+)\(move _5, copy _2\)"),
        "fits": ("advance", r"_12 = (\w+)\(copy _11, move _13\)"),
        "mask": ("place", r"_6 = (\w+)\(move _8, move _10\)"),
        "skip": ("handoff", r"_377 = (\w+)\(move _378, const 0_u64\)"),
    }
    ops = {"Lt": "<", "Le": "≤", "Gt": ">", "Ge": "≥", "Eq": "=", "Ne": "≠",
           "BitAnd": "&&&", "BitOr": "|||", "BitXor": "^^^"}
    masked = graphs.copy()
    values = {}
    for key, (fn, pattern) in slots.items():
        match, = re.finditer(pattern, masked[fn])
        value = match[1]
        values[key] = value if value.isdigit() else ops[value]
        masked[fn] = masked[fn][:match.start(1)] + "@" + key + masked[fn][match.end(1):]
    hashes = {k: digest(v) for k, v in masked.items()}
    if hashes != TEMPLATES:
        raise ValueError(f"unsupported allocation MIR: {[k for k in hashes if hashes[k] != TEMPLATES.get(k)]}")
    return """import Std

-- Generated by link_allocation_mir.py from Rust dev MIR.
namespace LinkAllocation.Mir

def bound := 2 ^ 64
def limit := {limit}
def sliver := {sliver}

structure Room where
  size : Nat
  start : Nat
  deriving DecidableEq, Repr

structure Request where
  size : Nat
  alignment : Nat
  deriving DecidableEq, Repr

def Request.a (q : Request) := max q.alignment 1

def power (a : Nat) := decide (a = 2 ^ Nat.log2 a ∧ Nat.log2 a < 64)

def padding (start a : Nat) :=
  if power a then ((bound - start) % bound) {mask} (a - 1)
  else if start % a = 0 then 0 else a - start % a

structure Cut where
  source : Room
  base : Nat
  tail : Room
  deriving DecidableEq, Repr

def split (r : Room) (n p : Nat) : Option Cut :=
  if r.size < n then none
  else if r.size - n < p then none
  else some ⟨r,r.start + p,⟨r.size - n - p,r.start + p + n⟩⟩

def place (q : Request) (r : Room) : Option Cut :=
  if r.size {tooSmall} q.size then none else split r q.size (padding r.start q.a)

def retain (r : Room) := decide (r.size {tail} sliver)
def invalidate (r : Room) (q : Request) := decide (r.size {invalidation} q.size)
def eligible (r : Room) (q : Request) := decide (q.size ≤ r.size)
def bypass (bytes : Bool) (n : Nat) := bytes || decide (n {skip} 0)

structure Cursor where
  next : Nat
  stop : Nat
  deriving DecidableEq, Repr

def aligned (x a : Nat) : Option Nat :=
  if power a then
    let y := x + (a - 1)
    if y < bound then some (y &&& ((bound - 1) ^^^ (a - 1))) else none
  else if x = 0 then some 0
  else
    let y := x - 1 - (x - 1) % a + a
    if y < bound then some y else none

def advance (atAddr : Option Nat) (n : Nat) (c : Cursor) : Option Nat × Cursor :=
  match atAddr with
  | none => (none,c)
  | some p =>
    if p + n < bound ∧ p + n {fits} c.stop then (some p,⟨p + n,c.stop⟩)
    else (none,c)

def append (c : Cursor) (q : Request) := advance (aligned c.next q.a) q.size c

end LinkAllocation.Mir
""".format(**values)


def rustc(src, *flags):
    subprocess.run(["rustc", "--edition=2024", *flags, src], check=True)


def compile_native(work):
    src = work / "lib.rs"
    mir = work / "spans.mir"
    lib = work / "libbald_elf_replace_spans.rlib"
    rustc(src, "--crate-name", "bald_elf_replace_spans", "--crate-type=rlib",
          f"--remap-path-prefix={work}=crates/bald-elf-replace-spans/src",
          "--extern", f"bald_arithmetic={work}/libbald_arithmetic.rlib",
          "--out-dir", work,
          f"--emit=mir={mir},link={lib}")
    rustc(HERE / "link_allocation_probe.rs", "-L", f"dependency={work}",
          "--extern", f"bald_elf_replace_spans={lib}", "-o", work / "native")
    return mir.read_text(), subprocess.check_output([work / "native"])


def controls(graphs):
    edits = [
        ("split", "checked_sub(copy _10, copy _3)", "checked_sub(copy _10, copy _2)"),
        ("cursor", "NonZero::<u64>::MIN", "NonZero::<u64>::MAX"),
        ("block_offset", "::rem(copy _1, copy _2)", "::div(copy _1, copy _2)"),
        ("next_block", "SubWithOverflow(copy _1, copy _4)", "SubWithOverflow(copy _1, copy _1)"),
        ("padding_needed", "Eq(copy _3, const 0_u64)", "Ne(copy _3, const 0_u64)"),
        ("search", "BTreeSet::<Room>::first(", "BTreeSet::<Room>::last("),
        ("advance", "((*_1).0: u64) = copy _11", "((*_1).0: u64) = copy _8"),
        ("handoff", "0: bb219, 1: bb220", "0: bb220, 1: bb219"),
        ("pow2_align_down", "BitAnd(copy _2, move _3)", "BitOr(copy _2, move _3)"),
    ]
    for fn, before, after in edits:
        if graphs[fn].count(before) != 1:
            raise ValueError(f"missing {fn} mutation")
        try:
            emit({**graphs, fn: graphs[fn].replace(before, after)})
        except ValueError as error:
            if "unsupported allocation MIR" in str(error):
                continue
            raise
        raise ValueError(f"accepted {fn} mutation")


def run(args, work):
    arithmetic = work / "arithmetic.mir"
    rustc(CRATES / "bald-arithmetic/src/lib.rs", "--crate-name", "bald_arithmetic",
          "--out-dir", work,
          "--crate-type=rlib", f"--emit=mir={arithmetic},link={work}/libbald_arithmetic.rlib")
    plan = args.plan.read_text()
    align = arithmetic.read_text()
    graphs = extract(args.spans.read_text(), plan, align)
    generated = emit(graphs)
    if args.write:
        TARGET.write_text(generated)
        return
    if TARGET.read_text() != generated:
        raise ValueError(f"stale {TARGET}")
    controls(graphs)
    source = CRATES / "bald-elf-replace-spans/src"
    for file in ["lib.rs", "cursor.rs"]:
        (work / file).write_bytes((source / file).read_bytes())
    linked, cases = compile_native(work)
    if emit(extract(linked, plan, align)) != generated:
        raise ValueError("native allocator differs from Cargo")
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkAllocationReplay.lean"],
                   input=cases, check=True)
    for file, before, after in [
        ("lib.rs", ".take(64)", ".take(65)"),
        ("lib.rs", "tail.size >= 16", "tail.size >= 17"),
        ("lib.rs", "room.size >= size", "room.size > size"),
        ("cursor.rs", "next <= self.end", "next < self.end"),
    ]:
        path = work / file
        old = path.read_text()
        if old.count(before) != 1:
            raise ValueError(f"missing mutation site {before}")
        path.write_text(old.replace(before, after))
        changed, rows = compile_native(work)
        if emit(extract(changed, plan, align)) == generated or rows == cases:
            raise ValueError(f"ineffective mutation {before}")
        path.write_text(old)
    print("Checked four allocator changes in Rust and translation, rejected nine unsupported MIR edits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", required=True, type=Path)
    parser.add_argument("--spans", required=True, type=Path)
    parser.add_argument("--write", action="store_true")
    with tempfile.TemporaryDirectory() as root:
        run(parser.parse_args(), Path(root))


if __name__ == "__main__":
    main()
