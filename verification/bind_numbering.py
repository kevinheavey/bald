"""Extract the keyless serial numbered vector and ShardNames operations.

Run with pinned Lean and Rust on PATH. Supply an ELF --clean-only --keep
directory containing input-parse and resolve-shards. See DriverBindNumbering.
Like driver_drain_extract, check operands and successors and pin the complete
typed MIR including erased statements. Review the paths before changing pins.

scripts/check-crates-aeneas.py --format elf --clean-only --keep OUT FORK input-parse resolve-shards
python3 verification/bind_numbering.py OUT FORK
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import ROOT, check, emit_mir

HERE = Path(__file__).resolve().parent
MID = "resolve_mid_exclusions"
WORK = MID + "::{closure#4}"
FIND = "<impl at crates/bald-resolve-shards/src/lib.rs:835:1: 835:32>::find_or_add"
ENTRY = "<impl at crates/bald-resolve-names/src/lib.rs:16:1: 16:16>::"


PINS = {
    "phase0": "0e775400cbfed38690c7f7a1e5617933b82f775561fbd2ad2c6142eadee9958d",
    "phase1": "8eefbeb1f0bd849a22a918f3043e6402aae336c6740774e585c46982506b5899",
    "caller0": "2fb6f909a281d4400b2c7fdbcafee08d9275f93944717a021180903cc8e0d973",
    "caller1": "32660ba81f460bf133b74f69a55ee2bbe3b081360ff1f27276eea3a2f1c9ef5c",
    "closure": "d6fc26b15bc0c341e95754422cdd665fd082fc7f25a5e30f770a25435eea3b49",
    "entry": "5c7518b339012a18df329b8415023798b6d52a75b0e74406424d72c2b1264b2b",
    "fresh0": "301df1999c20c4a497cc133373d565fcdc68a4570838f099e46ac1f600f9e85a",
    "fresh1": "ee7638cf6c7fc50ca176115ac84e167322e172bddee0eecf1837cf35caa7a5e8",
}


def functions(mir, name):
    return re.findall(r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.M | re.S)


def function(mir, name):
    body, = functions(mir, name)
    return body


def blocks(body):
    return {int(i): " ".join(c.split()) for i, c in
            re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)}


def need(body, *pieces):
    for piece in pieces:
        check(piece in body, f"expected {piece}")


def pin(name, *parts):
    digest = hashlib.sha256("\n".join(parts).encode()).hexdigest()
    check(digest == PINS[name], f"{name} MIR drift: {digest}")


def successor(code):
    n, = re.findall(r"(?:return: |goto -> )bb(\d+)", code)
    return int(n)


def phase(mir, checked):
    # On a successful resolve_phase1, no LazyTable implies no ranges.
    # All Some-only callbacks are opaque. Keep both capacity sources.
    body = function(mir, "resolve_phase1")
    mid = function(mir, "resolve_mid")
    d = 0 if checked else 2
    need(body, "debug storage => _2;", "debug files => _3;", "debug lld => _5;",
         f"_{67-d} = table(copy _2)", f"_{85-d} = Option::<&LazyTable>::filter",
         f"(copy _{67-d}, const ZeroSized:", f"_{84-d} = Option::<&LazyTable>::filter",
         f"(move _{85-d}, move _{86-d})", f"_{83-d} = Option::<&LazyTable>::and_then",
         f"(move _{84-d}, LazyTable::key_ranges)", f"_{82-d} = Option::<&[usize]>::filter",
         f"(move _{83-d}, const ZeroSized:", f"_{217-d} = Option::<&AtomicSketches>::map_or_else::<[usize; 16]",
         f"_{216-d} = Option::<[usize; 16]>::Some(move _{217-d})",
         f"_{220-d} = Option::<&[usize]>::map::<KeyedNames", f"(copy _{82-d}, move _{221-d})",
         f"_{223-d} = move _{147-d};", f"_{224-d} = move _{154-d};", f"_{225-d} = move _{152-d};",
         f"_{226-d} = move _{180-d};", f"_{227-d} = move _{153-d};",
         f"_{222-d} = Phase1::<'_> {{ per_file: move _{223-d}, slots: move _{224-d}, wrapped: move _{225-d}, "
         f"distinct: copy _{216-d}, real_bindings: move _{226-d}, unkeyed: move _{227-d}, keyed: copy _{220-d} }};",
         f"_0 = Result::<Phase1<'_>, anyhow::Error>::Ok(move _{222-d})")
    for local, flag in [(14, "true"), (15, "false")]:
        need(mid, f"_{local} = move _5;",
             f"resolve_mid_exclusions::<{flag}>(copy _1, copy _2, copy _3, copy _4, move _{local}, copy _6)")
    pin("phase" + str(d // 2), body, mid)
    return """
/-- Presence projection of the successful Phase1 constructor. The
partition callbacks are irrelevant in the absence of a lazy table. -/
def phase1_success (occ : Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (table : Option Unit) (keep useKeys : Unit → Bool)
    (ranges : Unit → Option Unit) (valid : Unit → Bool) : Phase1 :=
  let partition := (((table.filter keep).filter useKeys).bind ranges).filter valid
  ⟨occ,some estimates,partition.map fun _ => ()⟩
"""


def dispatch(mir, checked):
    body = function(mir, MID)
    b = blocks(body)
    # Checked addition in the bypassed keyed arm adds one local and block.
    d = 0 if checked else 1
    join = 38 - d
    serial = 42 - d
    out = 106 - d
    worker = 101 - d
    need(body, "debug storage => _2;", "debug files => _3;", "debug phase1 => _5;",
         "debug serial => _24;", "debug owned => _39;", f"debug number_shard => _{worker};",
         f"debug numbered => _{out};")
    for slot, field in enumerate(["per_file", "slots", "wrapped", "distinct", "real_bindings", "unkeyed", "keyed"]):
        # slots is subsequently moved into file_globals.
        need(b[3], f"_{17+slot} = " + ("copy" if slot == 3 else "move") + f" (_5.{slot}:")
    need(b[3], "_25 = current_num_threads()")
    need(b[4], "_24 = Eq(move _25, const 1_usize);")
    need(b[9], "_36 = &_23;", "Option::<KeyedNames<'_>>::as_ref(move _36)")
    need(b[10], "map_or::<usize", "(move _35, const 0_usize,")
    empty = function(mir, MID + "::{closure#2}")
    location, = re.findall(r"_1: &mut (\{closure@[^}]+\})", empty)
    need(empty, "_0 = Vec::<(usize, &mut [u32], &mut [u64])>::new()")
    need(b[13], "start: const 0_usize, end: const bald_resolve_types::NSHARDS",
         "as Iterator>::map", "(move _41, const ZeroSized: " + location + ")")
    need(b[14], "_39 = ", "as Iterator>::collect", "(move _40)")
    need(b[15], "_42 = &_23; _43 = discriminant((*_42));",
         f"switchInt(move _43) -> [1: bb16, 0: bb{join}, otherwise: bb24]")
    need(b[join], f"_{97-d} = &_23;", "::as_ref")
    need(b[join+1], "map_or::<&[u8]", f"(move _{96-d}, move _{98-d},")
    need(b[join+2], f"_{100-d} = key_words(copy _{95-d})")
    need(b[join+3], f"_{102-d} = &_20; _{103-d} = &_17; _{104-d} = &_19; _{105-d} = &_22;",
         f"_{worker} = " + "{closure@crates/bald-resolve-shards/src/lib.rs:433:24: 433:80}",
         f"seen: copy _{100-d}, distinct: move _{102-d}, storage: copy _2, per_file: move _{103-d}, "
         f"wrapped: move _{104-d}, unkeyed: move _{105-d}, files: copy _3",
         f"switchInt(copy _24) -> [0: bb{47-d}, otherwise: bb{serial}]")
    for i in [*range(15), *range(join, join+3), *range(serial, serial+4)]:
        check(successor(b[i]) == i+1, f"bb{i}")
    need(b[serial], f"_{110-d} = move _39;", f"_{109-d} = ", f"as IntoIterator>::into_iter(move _{110-d})")
    need(b[serial+1], f"_{108-d} = ", f"as Iterator>::enumerate(move _{109-d})")
    need(b[serial+2], f"_{107-d} = ", "as Iterator>::map", f"(move _{108-d}, copy _{worker})")
    need(b[serial+3], f"_{out} = ", "as Iterator>::collect", f"(move _{107-d})")
    check(successor(b[serial+4]) == 52-d, "numbered join")
    need(b[52-d], f"_{120-d} = &_{out};")
    check(successor(b[52-d]) == 53-d, "numbered slice")
    need(b[52-d], f"_{119-d} = ", f"as Deref>::deref(copy _{120-d})")
    need(b[53-d], "global_bases::<", f"(copy _{119-d}, move _{121-d})")
    pin("caller" + str(d), body.split("    bb0:")[0], empty,
        *(b[i] for i in [*range(16), *range(join, serial+5), 52-d, 53-d]))
    return """
def schedule (threads : Nat) (keyed : Option Unit) : Option (List (List Unit × Nat)) :=
  let serial := threads == 1
  let owned : List (List Unit) := (List.range bald_resolve_types.NSHARDS.val).map (fun _ => [])
  match keyed with
  | some _ => none
  | none => if serial then some owned.zipIdx else none
"""


def closure(mir):
    body = function(mir, WORK)
    reserve = function(mir, WORK + "::{closure#0}")
    empty, = re.findall(r"^const resolve_mid_exclusions::\{closure#4\}::promoted\[0\].*?^\}", mir, re.M | re.S)
    need(empty, "&[Occ; 0]", "_1 = [];")
    b = blocks(body)
    for slot, field in enumerate(["seen", "distinct", "storage", "per_file", "wrapped", "unkeyed", "files"]):
        need(body, f"debug {field} => (*((*_1).{slot}:", f"_{42+slot} = no_retag copy ((*_1).{slot}:")
    need(b[0], "_3 = copy (_2.0: usize); _4 = move (_2.1:", "_5 = const 0_u32;", "into_iter(copy _4)")
    need(b[1], "_7 = move _6;")
    need(b[2], "_9 = &mut _7;", "_8 = ", "Iterator>::next(copy _9)")
    need(b[3], "_10 = discriminant(_8); switchInt(move _10) -> [0: bb6, 1: bb5, otherwise: bb4]")
    need(b[6], "drop(_7)")
    need(b[8], "_17 = copy (*_43); _19 = &_3;", "s: move _19", "_16 = Option::<[usize; 16]>::map_or",
         "(move _17, const 0_usize, move _18)")
    need(reserve, "_5 = no_retag copy (_1.0: &usize);", "_3 = copy (*_5);", "_4 = Lt(copy _3, const 16_usize);",
         "_0 = copy _2[_3];")
    need(b[9], "_21 = ArenaAlloc::new(copy _44)")
    need(b[10], "_20 = hashbrown::table::HashTable", "with_capacity_in(copy _16, move _21)")
    for i in range(3):
        need(b[11+i], f"_{23+i} = ", f"as Deref>::deref(copy _{45+i})")
    need(b[14], "_26 = copy _27 as &[bald_resolve_occ::Occ]", "_28 = prefetch_ahead()")
    need(b[15], "_22 = ShardSymbols::<'_, '_> { shard: copy _3, per_file: copy _23, wrapped: copy _24, "
         "unkeyed: copy _25, file: const 0_usize, occurrences: move _26, ahead: move _28 };",
         "_30 = &mut _22; _33 = &mut _20; _32 = ShardNames::<'_>(copy _33); _31 = &mut _32;",
         "_34 = PtrMetadata(copy _48); _35 = copy _5;",
         "_29 = number_names::<ShardSymbols<'_, '_>, ShardNames<'_>>(copy _30, copy _31, move _34, move _35)")
    need(b[16], "_37 = copy _5; _36 = numbers_fit(move _37, copy _29)")
    need(b[17], "switchInt(move _36) -> [0: bb19, otherwise: bb18]")
    need(b[18], "_40 = copy _5; _41 = move _20; _0 = (move _40, copy _29, move _41); return;")
    need(b[20], "panic_fmt")
    path = [0, 1, 2, 3, 6, *range(8, 18)]
    for i, j in zip(path, path[1:]):
        if i != 3:
            check(successor(b[i]) == j, f"number_shard bb{i}")
    pin("closure", body, reserve, empty)


def table(shards, names, checked):
    # Rust HashTable contract: entry at the supplied hash with the
    # supplied equality predicate. Both comparisons widen u32 to usize,
    # injective on the target. Rehash returns exactly the confirmation.
    entries = []
    for op in ("matches", "global_index", "table_hash", "new"):
        bodies = functions(names, ENTRY + op)
        check(len(bodies) == (1 if op == "matches" else 2), op)
        entries.extend(bodies)
    test, index, _, hashed, _, new, _ = entries
    need(test, "_5 = copy ((*_1).0: u64);", "_4 = Eq(move _5, copy _2);",
         "switchInt(move _4) -> [0: bb2, otherwise: bb1]", "_7 = copy ((*_1).1: u32);",
         "_6 = move _7 as usize (IntToInt);", "_0 = Eq(move _6, copy _3);", "_0 = const false;")
    need(index, "_0 = copy ((*_1).2: u32);")
    need(hashed, "_0 = copy ((*_1).0: u64);")
    need(new, "_0 = ShardEntry { confirm: copy _1, name_len: copy _2, global_index: copy _3 };")
    find = function(shards, FIND)
    eq, key, vacant = [function(shards, FIND + f"::{{closure#{i}}}") for i in range(3)]
    need(find, "(_1: &mut ShardNames<'_>, _2: u64, _3: u32, _4: u32, _5: &mut u32)",
         "_17 = no_retag copy ((*_1).0:", "_11 = &_2;", "_12 = &_3;", "confirm: move _11, len: move _12",
         "::entry::<", "(copy _17, copy _2, move _10, const ZeroSized:", "_14 = &_4;", "_15 = &_2;",
         "_16 = &_3;", "keyed: move _14, added: copy _5, confirm: move _15, len: move _16",
         "::or_insert_with::<", "(move _9, move _13)", "::get(move _7)", "_0 = ShardEntry::global_index(copy _6)")
    need(eq, "_4 = move _5 as usize (IntToInt)", "ShardEntry::matches(copy _2, move _3, move _4)")
    need(key, "ShardEntry::table_hash(copy _2)")
    need(vacant, "fresh_entry(move _2, copy _6, move _3, move _4)")
    fresh = function(shards, "fresh_entry")
    need(fresh, "_6 = copy (*_2);", "ShardEntry::new(copy _3, copy _4, copy _5)")
    if checked:
        need(fresh, "_7 = AddWithOverflow(copy _1, copy _6)", "assert(!move (_7.1: bool)",
             "_5 = move (_7.0: u32);", "_8 = AddWithOverflow(copy (*_2), const 1_u32)",
             "assert(!move (_8.1: bool)", "(*_2) = move (_8.0: u32)")
        add = "x + y"
    else:
        need(fresh, "_5 = Add(copy _1, move _6)", "(*_2) = Add(copy (*_2), const 1_u32)")
        add = "ok (Std.U32.wrapping_add x y)"
    pin("entry", *entries, find, eq, key, vacant)
    pin("fresh" + str(int(not checked)), fresh)
    return f"""
/-- The HashTable API projected by (table_hash, matches), recording
the original allocation request, not a promise about capacity. -/
structure Shard (H : Type) where
  storage : H
  reserve : Std.Usize
  entries : Name → Option Std.U32

def with_capacity_in {{H : Type}} (reserve : Std.Usize) (storage : H) : Shard H :=
  ⟨storage, reserve, fun _ => none⟩

def add32 (x y : Std.U32) : Result Std.U32 := {add}

def shardNames {{H : Type}} : _root_.bald_resolve_names.number.Numbers (Shard H) where
  find_or_add t c len keyed added :=
    match t.entries (c,len) with
    | some i => ok (i,t,added)
    | none => do
      let i ← add32 keyed added
      let next ← add32 added 1#u32
      ok (i,{{ t with entries := Function.update t.entries (c,len) (some i) }},next)
"""


def translate(shards, names, checked):
    closure(shards)
    return """import DriverBindNumberingWalk
open Aeneas Aeneas.Std Result bald_resolve_shards
open _root_.bald_resolve_names (Name)
namespace DriverBindNumbering
""" + phase(shards, checked) + dispatch(shards, checked) + table(shards, names, checked) + """
variable {H A : Type}

def reserve (phase : Phase1) (s : Nat) : Option Std.Usize :=
  match phase.distinct with
  | none => some 0#usize
  | some ds => ds.val[s]?

def returned {X : Type} (call : Result X) : Option X :=
  match call.match with
  | .ok x => some x
  | _ => none

/-- The closure's Rust triple and an observation of the writes. -/
abbrev Row (H : Type) := (Std.U32 × Std.U32 × Shard H) × Walk

def number_shard (storage : H) (files : Slice A) (phase : Phase1)
    (ahead : Nat → Bool) (arg : List Unit × Nat) : Option (Row H) := do
  let keyed ← match arg.1 with
    | [] => some 0#u32
    | _ => none
  let s := arg.2
  let cap ← reserve phase s
  let extra := with_capacity_in cap storage
  let sym := symbols phase s (ahead s)
  let (added,finalState,t) ← returned (_root_.bald_resolve_names.number.number_names (callbacks sym) shardNames
    initial extra files.len keyed)
  let fits ← returned (bald_resolve_shard_state.numbers_fit keyed added)
  if fits then some ((keyed,added,t),finalState) else none

def numbered (threads : Nat) (storage : H) (files : Slice A)
    (phase : Phase1) (ahead : Nat → Bool) : Option (List (Row H)) := do
  let jobs ← schedule threads phase.keyed
  jobs.mapM (number_shard storage files phase ahead)

end DriverBindNumbering
"""


def controls(shards, names, checked):
    def reject(fn, old, new, source=shards):
        body = function(source, fn)
        check(body.count(old) == 1, f"stale control: {old}")
        changed = source.replace(body, body.replace(old, new), 1)
        try:
            if source is shards:
                translate(changed, names, checked)
            else:
                translate(shards, changed, checked)
        except ValueError:
            return
        raise ValueError(f"accepted mutation: {new}")

    d = 0 if checked else 1
    reject("resolve_phase1", f"_{223-2*d} = move _{147-2*d};", f"_{223-2*d} = move _{152-2*d};")
    reject("resolve_phase1", f"keyed: copy _{220-2*d}", "keyed: const None")
    reject("resolve_mid", "_14 = move _5;", "_14 = move _4;")
    reject(MID, "Eq(move _25, const 1_usize)", "Eq(move _25, const 2_usize)")
    reject(MID, "_41 = std::ops::Range::<usize> { start: const 0_usize", "_41 = start_at_one")
    reject(MID, f"1: bb16, 0: bb{38-d}", f"1: bb{38-d}, 0: bb16")
    reject(MID, f"_{105-d} = &_22;", f"_{105-d} = &_19;")
    reject(MID, f"0: bb{47-d}, otherwise: bb{42-d}", f"0: bb{42-d}, otherwise: bb{47-d}")
    reject(MID, f"Iterator>::enumerate(move _{109-d})", f"Iterator>::rev(move _{109-d})")
    reject(MID, f"(move _{108-d}, copy _{101-d})", f"(move _{108-d}, copy _{100-d})")
    reject(MID, f"_{120-d} = &_{106-d};", f"_{120-d} = &_{107-d};")
    reject(WORK, "_5 = const 0_u32;", "_5 = const 1_u32;")
    reject(WORK, "0: bb6, 1: bb5", "0: bb5, 1: bb6")
    reject(WORK, "_19 = &_3;", "_19 = &_16;")
    reject(WORK + "::{closure#0}", "copy _2[_3]", "copy _2[0]")
    reject(WORK, "with_capacity_in(copy _16", "with_capacity_in(const 0_usize")
    reject(WORK, "shard: copy _3", "shard: const 0_usize")
    reject(WORK, "unkeyed: copy _25", "unkeyed: copy _24")
    reject(WORK, "_34 = PtrMetadata(copy _48)", "_34 = PtrMetadata(copy _45)")
    reject(WORK, "copy _31, move _34, move _35", "copy _31, move _35, move _34")
    reject(WORK, "numbers_fit(move _37, copy _29)", "numbers_fit(move _37, copy _37)")
    reject(WORK, "0: bb19, otherwise: bb18", "0: bb18, otherwise: bb19")
    reject(WORK, "(move _40, copy _29, move _41)", "(copy _29, move _40, move _41)")
    reject(FIND, "_12 = &_3;", "_12 = &_4;")
    reject(FIND + "::{closure#2}", "copy _6, move _3, move _4", "copy _6, move _3, move _2")
    reject("fresh_entry", "copy _3, copy _4, copy _5", "copy _3, copy _5, copy _4")
    reject(ENTRY + "matches", "Eq(move _6, copy _3)", "Eq(move _6, copy _6)", names)


def extract(checked, directory):
    mode = str(checked).lower()
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
    files = []
    for part in ("shards", "names"):
        path = directory / f"{part}.mir"
        emit_mir("bald-resolve-" + part, path)
        files.append(path.read_text())
    code = translate(*files, checked)
    controls(*files, checked)
    (directory / "DriverBindNumberingMir.lean").write_text(code)
    print(f"overflow checks and debug assertions {mode}: typed MIR and rejection controls passed", flush=True)


def verify(catalog, fork, directory, mode):
    root = catalog / "elf"
    deps = ["resolve-shards", "resolve-names", "resolve-walk", "input-parse", "input-name", "output-apply-types"]
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fork / "backends/lean",
                                   text=True).strip()
    paths = [directory, *(root / mode / dep / "clean" for dep in deps), root / "modules", root / "reference"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([*map(str, paths), libs]))
    audits = set()
    modules = ["DriverObjectIdBridge", "DriverObjectIdBridgeRows", "DriverProductionNames",
               "DriverProductionNamesRows", "DriverProductionNamesBind",
               "DriverBindNumberingWalk", "DriverBindNumberingMir", "DriverBindNumbering",
               "DriverBindNumberingCalls", "DriverBindNumberingFresh", "DriverBindNumberingNames", "DriverBindNumberingControls",
               "DriverBindNumberingOne"]
    for name in modules:
        path = directory / f"{name}.lean"
        if name != "DriverBindNumberingMir":
            path.write_text((HERE / "aeneas" / path.name).read_text())
        print(f"{mode}: {name}", flush=True)
        result = subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", path.name],
                                cwd=directory, env=env, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for lemma, axioms in re.findall(r"^'DriverBindNumbering\.(\w+)' (?:does not depend on any axioms|"
                                        r"depends on axioms: \[(.*?)\])$", result.stdout, re.M):
            check(not axioms or set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, lemma)
            audits.add(lemma)
    check(audits == {"enabled", "same_cursor", "shard_index", "eligibility", "listed", "plus", "finds", "jobs", "capacity",
                     "ordered", "number_names", "actual", "fresh", "reached", "empty_files", "entries", "rejects", "single"}, "missing audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path, help="--keep root for ELF input-parse resolve-shards")
    parser.add_argument("fork", type=Path)
    parser.add_argument("--keep", type=Path, help="new output directory for both modes")
    args = parser.parse_args()
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    subprocess.run([ROOT / "scripts/check-aeneas-build.sh", args.fork.resolve()], check=True)
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True)
    check("commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a" in version, "expected pinned rustc")
    with tempfile.TemporaryDirectory() as tmp:
        out = args.keep.resolve() if args.keep else Path(tmp)
        for mode in ("checked", "unchecked"):
            directory = out / mode
            directory.mkdir(parents=True)
            extract(mode == "checked", directory)
            verify(args.catalog.resolve(), args.fork.resolve(), directory, mode)


if __name__ == "__main__":
    main()
