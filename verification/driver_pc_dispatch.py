"""Lower the ordinary success slice of the two production dispatchers.

Run python3 verification/driver_pc_dispatch.py with rust-toolchain.toml.
As in bind_orphans.py, the reviewed MIR lowering is trusted. Hashes pin
surrounding blocks including operands, captures and all outgoing edges.
We read the classifier only up to its header borrow and again at Place.
The missing interval has exactly the per-row contract in the Lean file.
"""
import hashlib
import os
from pathlib import Path
import re
import tempfile

from proof_mir import ROOT, check, emit_mir

TARGET = ROOT / "verification/aeneas/DriverPcDispatchMir.lean"
CRATES = ("performance-policy", "layout-default-names", "layout-bin-core", "layout-bin-serial")


def blocks(text, head):
    body = re.findall(r"^(?:" + head + r")[^\n]*\{\n(.*?)^\}", text, re.M | re.S)
    check(len(body) == 1, head)
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body[0], re.M | re.S)
    result = {int(i): " ".join(b.split()) for i, b in pairs}
    check(result and len(result) == len(pairs), head)
    return result


def function(text, name):
    root, *indices = name.split("/")
    return blocks(text, re.escape("fn " + root + "".join("::{closure#" + i + "}" for i in indices) + "("))


def review(label, pieces, expected, *ops):
    region = "\n".join(f"{j} bb{i} {piece[i]}" for j, (piece, indices) in enumerate(pieces) for i in indices)
    for op in ops:
        check(op in region, f"{label} missing operand {op}")
    actual = hashlib.sha256(region.encode()).hexdigest()
    check(actual == expected, f"review {label} MIR, got {actual}")


def whole(code):
    return code, sorted(code)


def one(pattern, text):
    values = re.findall(pattern, text)
    check(len(values) == 1, pattern)
    return values[0]


def modes(names):
    def method(name):
        return blocks(names, r"fn <impl at [^\n]*>::" + name + r"\(_1: ")

    new = method("new")
    review("LinkMode", [whole(new)], "2ab88e768c5e0f2e8694bac4c3224010911310492fb7d3f95995cc592d693f3f", "_3 = (copy _1, copy _2)",
           "0: bb1, otherwise: bb2", "0: bb6, otherwise: bb4", "_0 = LinkMode::Gnu;")
    source = (ROOT / "crates/bald-layout-default-names/src/lib.rs").read_text()
    check("pub enum LinkMode {\n    Gnu," in source, "GNU discriminant")
    order = (ROOT / "crates/bald-layout-bin-serial/src/lib.rs").read_text()
    check(re.findall(r"^    (\w+)\(", one(r"enum Item[^\n]*\{([^}]+)\}", order), re.M)
          == ["Warning", "Merge", "Property", "RiscvAttributes", "EhFrame", "Place"], "Place discriminant")

    def tags(name):
        b = method(name)
        check(b[1] == "_0 = const false; goto -> bb3;" and b[2] == "_0 = const true; goto -> bb3;"
              and b[3] == "return;", name)
        cases = one(r"^_2 = discriminant\(_1\); switchInt\(move _2\) -> \[((?:\d+: bb2, )+)otherwise: bb1\];$", b[0])
        return list(map(int, re.findall(r"(\d+): bb2", cases)))
    return tags("relocatable"), tags("lld"), tags("preserves_groups")


def lower(policy, names, core, serial, checked):
    reloc, lld, groups = modes(names)
    # Confirm the field read by parallel_bin, and the two production flags
    # used along the ordinary successful Place path.
    policy_src = (ROOT / "crates/bald-performance-policy/src/merge.rs").read_text()
    check("pub struct MergePolicy {\n    large_shards_min_bytes: u64,\n    parallel_bin_min_sections: usize,"
          in policy_src, "policy field 1")
    mbind_src = (ROOT / "crates/bald-layout-mbind/src/lib.rs").read_text()
    mask = int(one(r"pub const FLAG: u64 = (0x[\da-fA-F_]+);", mbind_src), 16)
    prod = blocks(policy, "const merge::PRODUCTION:")
    cutoff = int(one(r"parallel_bin_min_sections: const (\d+)_usize", " ".join(prod.values())))
    compare = blocks(policy, r"fn merge::<impl at [^\n]*>::parallel_bin\(")
    check(compare == {0: "_3 = copy (_1.1: usize); _0 = Ge(copy _2, move _3); return;"}, "parallel_bin")
    threshold = blocks(serial, "const PARALLEL:")
    shift = int(one(r"^_0 = Shl\(const 1_usize, const (\d+)_i32\); return;$", threshold[1]))
    check(shift < 64 and threshold[0] == f'_1 = const {shift}_i32 as u32 (IntToInt); '
          f'_2 = Lt(move _1, const 64_u32); assert(move _2, "attempt to shift left by `{{}}`, which would overflow", '
          f'const {shift}_i32) -> [success: bb1, unwind continue];', "PARALLEL")
    c = function(core, "bin_core")
    b = function(serial, "bin")
    s = function(serial, "bin_impl")

    def closure(i):
        return function(serial, "bin_impl/" + i)

    # Same map at both sites. Both read the section slice, never the
    # count of retained headers. The common check reads the last file.
    count = function(core, "bin_core/2")
    check(count == closure("7") == {
        0: "_3 = no_retag copy (*_2); _4 = no_retag copy ((*_3).13: &[bald_elf_abi::Shdr]); "
           "_0 = PtrMetadata(copy _4); return;"}, "sections.len")
    review("core", [(c, [*range(27, 45), 73, 74, 75, 76, 81, 82, 83, 84, 173, 174]),
                    whole(function(core, "bin_core/3")), whole(function(core, "bin_core/6")), whole(b)],
           "f47ac56e5239fd7d9d494b99d6dcd0b077e88734432f2042ae1ac92dd87ffd77", "iter(copy _5)", "sum::<usize>(move _55)",
           "MergePolicy::parallel_bin(const bald_performance_policy::merge::PRODUCTION, copy _54)",
           "switchInt(move _69) -> [0: bb42, otherwise: bb73]", "switchInt(copy _57) -> [0: bb73, otherwise: bb43]",
           "switchInt(move _71) -> [0: bb44, otherwise: bb73]", "switchInt(move _72) -> [0: bb45, otherwise: bb73]",
           "last(copy _5)", "_3 = &((*_4).10:", "is_some(move _3)", "_8 = &(_5.3:", "is_some(move _8)")
    # Resolve the two pairs of actual const-generic operands by their CFG edges.
    no, yes = one(r"0: bb(\d+), otherwise: bb(\d+)", c[75])
    plain, routed = one(r"0: bb(\d+), otherwise: bb(\d+)", b[1])

    def common(edge):
        return one(r"bin_serial::bin::<(true|false)>\(copy _1, copy _3, copy _5, copy _12, copy _7, copy _8\)", c[int(edge)])

    def routing(edge):
        return one(r"bin_impl::<'_, '_, COMMON, (true|false)>\(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6\)", b[int(edge)])

    # The scriptless return copies _24 and the very same vector _43.
    delta = 0 if checked else 2
    review("serial", [(s, [*range(0, 51), 65, 66, 151-delta, *range(87, 96), 113, 126])],
           "866fc8596f5f16fe322687731faed758cf87a5d719b3896a6593f27444159a8e" if checked else "423e3b767454e41eef1ef965d06f380bcbcbb794c69911be8d0f0865d0b6d97c",
           "LinkMode::relocatable(move _11)", "relocatable: move _61", "_61 = &_10", "discarded: copy _4",
           "iter(copy _3)", "sum::<usize>(move _66)", "Ge(copy _65, const PARALLEL)",
           "0: bb42, otherwise: bb41", "_69 = const false", "Gt(move _71, const 1_usize)",
           "0: bb48, 1: bb47", "run: move _105, classify: move _106", "try_for_each::<",
           "_96 = &mut _75; _97 = &mut _43", "assign: move _96, placements: move _97",
           "0: bb65, 1: bb51", "outsecs: move _172, placements: move _177")
    workers = int(one(r"Gt\(move _71, const (\d+)_usize\)", s[43]))
    first_file = int(one(r"start: const (\d+)_usize, end: move _103", s[48]))
    # The same file index goes to run and classify. The same arena slice
    # goes to assign and placements.push, after the items call succeeds.
    review("borrow", [whole(closure(i)) for i in ("11", "11/0", "10", "10/0", "10/1")],
           "b7c33586f2aff1feaee22e4f3d468e9f18033c6392cc6f32e121f495f4f82f13", "_3 = (copy _2, move _4)", "_3 = (move _4, copy _2)", "file_idx: move _13",
           "file_placements: copy _4", "call_mut(copy _3, move _9)", "0: bb5, 1: bb6",
           "push(copy _20, copy _4)", "(*_11)[_4]", "_3 = PtrMetadata(copy _13)",
           "out_sec: const bald_layout_placement::DROPPED, offset: const 0_u64",
           "slice::<Placement>(copy _2, move _3, move _8)", "_3 = (move _4, copy _7, copy _2)")
    r = closure("6")
    review("enumeration", [(r, [*range(10), *range(32, 42), 45, 260-delta, *range(262-delta, 267-delta), 269-delta]),
                           whole(closure("6/2")), whole(closure("6/3"))],
           "e030c8b00f77becda10324ba9fdabd3a06ed80202c6696f1ced6ae064503abe1" if checked else "40089d8e33ad675bd8f7ce2ee324eb4025e040dbafc934bda77b72002bf13127",
           "LinkMode::preserves_groups", "0: bb32, otherwise: bb10", "obj__sections:",
           "0: bb2, otherwise: bb1", "_0 = const false", "_0 = Not(move _3)",
           "(move _59, move _60)", "(move _63, copy _54)", "(move _58, move _62)",
           "next(copy _66)", "0: bb40, 1: bb39", "_68 = copy ((_65 as Some).0: usize)",
           "shndx: copy _68", ">::Place(copy", "::call_mut(copy _3,", "0: bb37, 1:")
    starts = [int(one(r"start: const (\d+)_usize, end: copy _55", r[i])) for i in (32, 33)]
    # Project away auxiliary vectors. For ordinary Place, no script,
    # uniqueness, deferred link, incremental padding or MBIND host.
    a = closure("9")
    review("assign", [(a, [0, 1, 3, *range(21, 27), 28, *range(30, 35), 44, 52, *range(56, 61),
                            67, 73, 75, 78, 79, 83, 84, 85, 86, 90, 93, 94, 98, 99])],
           "20fc0e0ba4c762d981faf7c1c3d65f2763de13ac11330925a0b810eb39be8478", "5: bb3", "((_4 as Place).0:", "_42 = copy (_41.0: usize)",
           "0: bb28, otherwise: bb27", "0: bb44, otherwise: bb35", "0: bb52, otherwise: bb45",
           "0: bb75, otherwise: bb74", "get_default_sec(copy _215, copy _44, copy _47, copy _48)",
           "index_mut(move _143, move _144)", "_145 = copy _50", "_153 = copy ((*_5).3: u16)",
           "store(copy _142, copy _150, move _153, move _154, move _155)", "0: bb90, 1: bb87",
           "write_row(copy _3, copy _42, move _166, copy _159)", "0: bb98, otherwise: bb95")
    return render(mask, cutoff, shift, reloc, lld, groups, common(no), common(yes), routing(plain),
                  routing(routed), workers, first_file, *starts)


def render(mask, cutoff, shift, reloc, lld, groups, no, yes, plain, routed, workers, start, early, late):
    return f"""import DriverPcDispatchRows

/- Generated and checked against both MIR modes by driver_pc_dispatch.py.
Successful ordinary projection only. Emit f j = none denotes a continue
without sink effects. Some x denotes Place at j with the fields x, no
unique host, orphan rank and no deferred link. Auxiliary vectors are
erased. Prior to each assignment the caller supplies only this input.
Assume normal allocation, defaults, standard iterator, Try and borrow
semantics, returning auxiliary calls and valid slices. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open bald_layout_merge_types (OutputSectionId)
open DriverPcHosts
namespace DriverPcDispatch.Mir

structure File where
  count : Nat
  common : Bool
  machine : Std.U16

structure Options where
  mode : Nat
  fragment : Bool
  script : Bool
  incremental : Bool
  unique : Bool
  mbind : Bool

def relocatable (mode : Nat) := {reloc}.contains mode
def lld (mode : Nat) := {lld}.contains mode
def preservesGroups (mode : Nat) := {groups}.contains mode

def parallelBin (sections : Nat) : Bool := decide (sections ≥ {cutoff})
def classified (sections threads : Nat) : Bool :=
  if sections ≥ 1 <<< {shift} then decide (threads > {workers}) else false

inductive Target where
  | parallel
  | serial (common routing : Bool)
  deriving DecidableEq, Repr

def bin (common fragment : Bool) : Target :=
  if fragment then .serial common {routed} else .serial common {plain}

def bin_core (opts : Options) (files : List File) : Target :=
  let parallel := parallelBin (files.map File.count).sum
  if !relocatable opts.mode && parallel && !opts.unique && !opts.mbind then .parallel
  else if files.getLast?.any File.common then bin {yes} opts.fragment
  else bin {no} opts.fragment

-- bin_impl::classify bb32..40. The deferred predicate short circuits
-- before any flag load for a final link.
def indices (partialLink : Bool) (linkOrder : Nat → Bool) (count : Nat) :=
  let deferred := fun j => partialLink && linkOrder j
  ((List.range count).drop {early}).filter (fun j => !deferred j) ++
    ((List.range count).drop {late}).filter deferred

-- Interface at classify bb41 and the Place constructor. Other outcomes
-- include errors and non-Place sink calls, distinct from a silent skip.
inductive Exit where
  | skip
  | place (shndx : Nat) (input : StoreInput.Item) (unique hasSpec deferred : Bool)
  | other

abbrev Classifier := Nat → Nat → Exit

def Exit.input : Exit → Option StoreInput.Item
  | .place _ x _ _ _ => some x
  | _ => none

def Exit.ordinary (j : Nat) : Exit → Prop
  | .skip => True
  | .place n x unique hasSpec deferred =>
      n = j ∧ unique = false ∧ hasSpec = false ∧ deferred = false ∧
        x.flags.val &&& {mask} = 0
  | .other => False

def projected (classifyRow : Classifier) : Emit :=
  fun file j => (classifyRow file j).input

abbrev Table := Slice Placement

-- Successful Item::Place arm of assign, through bb98. n is the
-- current shndx, and only the translated lookup chooses the id.
def sink (machine : Std.U16) (j : Nat) (item : Option StoreInput.Item)
    (out : OutSecs) (table : Table) (next : OutSecs) (after : Table) : Prop :=
  match item with
  | none => next = out ∧ after = table
  | some x => ∃ n : Std.Usize, ∃ i mid k s o t,
      n.val = j ∧ out.get_default_sec x.called x.flags x.kind = ok (i,mid) ∧
      OutputSectionId.index i = ok k ∧ mid.secs.val[k.val]? = some s ∧
      store s x.stored machine false false = ok (.Ok o,t) ∧
      write_row table n i o = ok after ∧ next = {{mid with secs := mid.secs.set k t}}

-- next/continue and the success edge of sink both recur at bb37.
def classify (machine : Std.U16) (row : Nat → Option StoreInput.Item) (order : List Nat)
    (out : OutSecs) (table : Table) (last : OutSecs) (final : Table) : Prop :=
  order.foldr (fun j rest s u => ∃ t v, sink machine j (row j) s u t v ∧ rest t v)
    (fun s u => last = s ∧ final = u) out table

-- bb48 try_for_each. For run's fresh arena borrow, the very same
-- slice is captured by assign and pushed after classify succeeds.
def run (files : List File) (emit : Emit) (links : Nat → Nat → Bool)
    (last : OutSecs) (tables : List Table) : Prop :=
  ((List.range files.length).drop {start}).foldr (fun file rest out placed =>
    ∃ obj, ∃ n : Std.Usize, ∃ mid table, files[file]? = some obj ∧ n.val = obj.count ∧
      classify obj.machine (emit file) (indices false (links file) obj.count)
        out (blank n) mid table ∧ rest mid (placed ++ [table]))
    (fun out placed => last = out ∧ tables = placed) initial []

-- The case of interest ends with the two fields of BinCore in bb89.
-- Other targets are outside this success relation.
def bin_impl (opts : Options) (files : List File) (masks threads : Nat)
    (emit : Emit) (links : Nat → Nat → Bool) (last : OutSecs) (tables : List Table) : Prop :=
  bin_core opts files = .serial false false ∧
  relocatable opts.mode = false ∧ lld opts.mode = false ∧ preservesGroups opts.mode = false ∧
  opts.script = false ∧ opts.incremental = false ∧ opts.unique = false ∧ opts.mbind = false ∧
  files.length ≤ masks ∧ (files.map File.count).sum ≤ Std.Usize.max ∧
  classified (files.map File.count).sum threads = false ∧ run files emit links last tables

end DriverPcDispatch.Mir
"""


def controls(inputs, checked, expected):
    edits = [
        (0, "parallel_bin_min_sections: const 8192_usize", "parallel_bin_min_sections: const 14_usize"),
        (0, "_0 = Ge(copy _2, move _3);", "_0 = Gt(copy _2, move _3);"),
        (1, "[1: bb2, 7: bb2, 8: bb2, otherwise:", "[0: bb2, 7: bb2, 8: bb2, otherwise:"),
        (2, "last(copy _5)", "first(copy _5)"),
        (2, "bald_layout_bin_serial::bin::<false>", "bald_layout_bin_serial::bin::<true>"),
        (2, "switchInt(copy _57) -> [0: bb73", "switchInt(copy _57) -> [0: bb43"),
        (3, "COMMON, false>(copy _1", "COMMON, true>(copy _1"),
        (3, "(*_1).9: &bool", "(*_1).7: &bool"),
        (3, "5: bb3, otherwise: bb2", "5: bb4, otherwise: bb2"),
        (3, "0: bb52, otherwise: bb45", "0: bb45, otherwise: bb52"),
        (3, "Ge(copy _65, const PARALLEL)", "Gt(copy _65, const PARALLEL)"),
        (3, "end: move _103", "end: move _102"),
        (3, "(move _58, move _62)", "(move _62, move _58)"),
        (3, "_0 = Not(move _3);", "_0 = copy _3;"),
        (3, "shndx: copy _68", "shndx: copy _67"),
        (3, "0: bb37, 1: bb265" if checked else "0: bb37, 1: bb263", "0: bb40, 1: bb265"),
        (3, "file_placements: copy _4", "file_placements: copy _8"),
        (3, "_3 = (move _4, copy _7, copy _2)", "_3 = (move _4, copy _7, copy _1)"),
        (3, "push(copy _20, copy _4)", "push(copy _20, copy _7)"),
        (3, "write_row(copy _3, copy _42", "write_row(copy _3, copy _2"),
        (3, "placements: move _177", "placements: move _173"),
    ]
    for index, before, after in edits:
        check(before in inputs[index], before)
        mutated = inputs.copy()
        mutated[index] = inputs[index].replace(before, after)
        try:
            found = lower(*mutated, checked)
        except ValueError:
            continue
        check(found != expected, f"missed {before}")
    return len(edits)


def main():
    # proof_mir may use a shared pre-emission directory. Require a fresh
    # Cargo invocation with the requested profile in each mode here.
    os.environ.pop("BALD_MIR_DIR", None)
    for checked in (True, False):
        flag = str(checked).lower()
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
        with tempfile.TemporaryDirectory() as folder:
            inputs = []
            for name in CRATES:
                path = Path(folder) / (name + ".mir")
                emit_mir("bald-" + name, path)
                inputs.append(path.read_text())
            text = lower(*inputs, checked)
            check(text == TARGET.read_text(), f"stale {TARGET.name}")
            count = controls(inputs, checked, text)
            print(f"overflow and debug assertions {flag}: {TARGET.name} matched, {count} mutations rejected", flush=True)


if __name__ == "__main__":
    main()
