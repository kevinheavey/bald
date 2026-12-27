"""Check the merge and COMMON portion of bin_finish on fresh development MIR.

Run with pinned lean and rustc on PATH. Use --mir-only for the two
standalone proofs or --hosts ROOT --fork FORK to include the PC pair.
ROOT/{checked,unchecked}/proofs hold the per-mode import closure of
DriverPcHostsVector and DriverPcHostsGeometry from the clean ELF
catalog. ROOT/elf/reference contains the reference imports including
DriverGnuDomainExamples. Use --keep NEW to retain MIR and Lean output.

The trusted projection checks the typed functions, operand roles and
normal edges. Reviewed digests also cover statements whose values we
erase. Emit only the paths ending at the script test immediately after
TLS COMMON. This verifier never invokes the layout-bin catalog.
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
WRITER = "<impl at crates/bald-layout-merge-types/src/lib.rs:439:1: 439:41>::"
ROWS = "merge::<impl at crates/bald-layout-placement/src/merge.rs:24:1: 24:29>::from_assigned"
FINISH = """finish_merge_dedup follows_default name_sections input_sections store_entry_sizes
take_small_data take_small_data::{closure#0} place_shards names_of_outputs place_names
append_tails plan_writes rebased_tables rebase_tables finish_tables""".split()
PINS = {
    "caller": ("dab57d3fe560496055e9d353ce306baf97d4f242f9fe1e778c2b495922981963", "dab57d3fe560496055e9d353ce306baf97d4f242f9fe1e778c2b495922981963"),
    "finish": ("308627feea02c6565f1b4ef14942bdcea32353e2c64feaa54913824501dd7e12", "308627feea02c6565f1b4ef14942bdcea32353e2c64feaa54913824501dd7e12"),
    "writer": ("6a43c3259caf61d4a5505930d9eae41e2c8ff23a30d38cc45ec0120c332ff7e2", "31c9d6aab184af3482a2fa5f2d2537a8cc69768957376161826dd6e0771e3c95"),
    "rows": ("872bdfee54ecfb71113d743b3a92d81441ea708bd94cf4035931af2951f397a7", "f771834734ef3442844438e0e3e7127ed7926fe3a024b92f5ec71530f71e461c"),
}


def function(text, name):
    body, = re.findall(r"^fn " + re.escape(name) + r"\(.*?^\}", text, re.M | re.S)
    return body


def blocks(body):
    return {int(n): b for n, b in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)}


def pin(checked, name, *parts):
    digest = hashlib.sha256("\n".join(parts).encode()).hexdigest()
    check(digest == PINS[name][int(not checked)], f"{name} MIR drift: {digest}")


def need(code, *fragments):
    pos = 0
    for part in fragments:
        found = code.find(part, pos)
        check(found != -1, f"missing or reordered MIR: {part}")
        pos = found + len(part)


def edge(b, src, value):
    # Unconditional normal successor, or an explicit discriminant value.
    if value is None:
        dst, = re.findall(r"(?:return: |success: |goto -> )bb(\d+)", b[src])
    else:
        dst, = re.findall(r"(?:\[|, )" + str(value) + r": bb(\d+)", b[src])
    return int(dst)


def route(b, *path):
    for start, end in zip(path, path[1:]):
        src, value = start if isinstance(start, tuple) else (start, None)
        dst = end[0] if isinstance(end, tuple) else end
        check(edge(b, src, value) == dst, f"bb{src} does not lead to bb{dst}")


def helpers(f):
    # Empty range in each helper. In particular, no call to get_sec,
    # entry_size or flag update precedes the first next.
    for name, arg, start, test, stop in [
        ("name_sections", 1, 3, 6, 9), ("input_sections", 2, 3, 6, 9),
        ("store_entry_sizes", 1, 0, 3, 6), ("names_of_outputs", 1, 1, 4, 7),
    ]:
        b = blocks(f[name])
        need(b[start], f"PtrMetadata(copy _{arg})", "start: const 0_usize", "end: move", "::into_iter")
        need(b[test-1], "::next(")
        route(b, *range(test), (test, 0), stop)
        need(b[stop], "return;")
    need(f["name_sections"], "RangeTo", "RangeTo", "::with_capacity(")
    need(f["input_sections"], "from_usize_unchecked(const 0_usize)", "PtrMetadata(copy _2)", "from_elem")
    need(f["follows_default"], "::is_some_and")
    need(f["store_entry_sizes"], "SHF_MERGE", "SHF_STRINGS")
    b = blocks(f["take_small_data"])
    need(b[0], "::first(copy _1)")
    need(b[1], "is_some_and")
    need(f["take_small_data::{closure#0}"], ".3: u16", "Eq(move _3, const bald_elf_types::EM_RISCV)")
    route(b, 0, 1, (2, 0), 5, 18)
    need(b[5], "_0 = Option::<(OutputSectionId, u64, u64)>::None")
    need(f["names_of_outputs"], "Option::<MergeNameId>::None", "from_elem", "(move _4, copy _2)")
    b = blocks(f["place_shards"])
    need(b[0], "&(*_3)", "PtrMetadata(move _7)", "names_of_outputs(copy _2, move _6)")
    need(b[4], "place_names::<SHARDS>(copy _1, copy _12, copy _3, copy _14, copy _4)")
    route(b, *range(5), (5, 0), 7, (9, 0), (10, 0), 11)
    need(b[7], "name_of_output: move _19", "::Ok(")
    b = blocks(f["place_names"])
    need(b[0], "PtrMetadata(copy _2)", "start: const 0_usize")
    need(b[2], "::next(")
    need(b[5], "(_10 as Some)", "PtrMetadata(copy _2)", "Lt(copy _13, copy _15)", "assert(move _16")
    need(b[7], "_14 = copy (*_2)[_13]", "discriminant(_14)")
    route(b, 0, 1, 2, (3, 1), 5, (7, 0), 2, (3, 0), 6, 21)
    need(b[6], "_0 = Option::<usize>::None")
    b = blocks(f["append_tails"])
    need(b[0], "discriminant(_1)")
    need(b[2], "::into_iter(copy _2)")
    need(b[4], "::next(")
    route(b, (0, 0), 2, 3, 4, (5, 0), 8)
    need(b[8], "return;")
    need(f["rebased_tables"], "&mut _2", "rebase_tables::<SHARDS>(copy _1, copy _8, copy _3", "_0 = move _2;")
    need(f["rebase_tables"], "::iter_mut", "(copy _1, copy _2)", "::zip", "::enumerate", "::for_each_par")
    b = blocks(f["finish_tables"])
    need(b[0], "(_5.3: &[bool])", "::contains(")
    route(b, 0, (1, 0), *range(3, 8))
    need(f["finish_tables"], "_13 = move _3;", "::into_iter(move _13)", "::map", "::collect")


def writes(text, plan, checked):
    # Vec::new streams, None arm of each shard's writes, drop sizes
    # and aligns, then next. This is a real loop, not zero iterations.
    b = blocks(plan)
    need(b[0], "PtrMetadata(copy _5)", "::new(move _7)")
    need(b[1], "_8 = Vec", "::new()")
    need(b[2], "_12 = move _2;", "::into_iter(move _12)")
    need(b[3], "::enumerate(move _11)")
    need(b[6], "::next(copy _15)")
    need(b[9], "(_14 as Some)", "discriminant((_18.2: std::option::Option")
    route(b, *range(7), (7, 1), (9, 0), 47, 46, 6, (7, 0), 10, 30, 31, (32, 0), 33, 36, 38)
    need(b[30], "&mut _6", "_49 = move _8;", "push_all_rebased(move _48, copy _1, move _49)")
    need(b[33], "_53 = move _6;", "::finish(move _53)")
    need(b[36], "::Ok(move _52)")
    new, push, finish = [function(text, WRITER + op) for op in ("new", "push_all_rebased", "finish")]
    need(new, "::new()", "::new()", "groups: move _2, section_ends: move _3, output_section_count: copy _1")
    need(push, "Par::into_iter", "(copy _2, copy _3)", "::map", "::collect", "::is_empty(",
         "copy ((*_1).2: usize)", "::resize(move _10, move _11, const 0_u32)", "::into_iter", "::next")
    # The builder resizes even on empty streams. Only groups survive finish.
    p = blocks(push)
    route(p, 0, 1, 2, 3, (4, "otherwise"), 5, edge(p, 5, None), 6, 7, 8, (9, 0), 12)
    ok = edge(p, 12, None)
    need(p[ok], "::Ok(const ())")
    need(p[edge(p, ok, None)], "return;")
    need(finish, "_2 = move (_1.0:", "groups: move _2", "drop((_1.1:")
    pin(checked, "writer", new, push, finish)


def assigned(text, checked):
    body = function(text, ROWS)
    if checked:
        need(body, "placements: copy _2", "::all::", "switchInt(move _4) -> [0: bb5, otherwise: bb6]")
        route(blocks(body), 0, 1, 2, 3, (4, "otherwise"), 6, 7, 8, 9)
    else:
        check("::all::" not in body, "unexpected map check")
        route(blocks(body), 0, 1, 2, 3)
    need(body, "= &_1;", "::len(", "start: const 0_usize", "end: move", "move _3;",
         "::map::", "::collect::", "move _1;", "MergeRows::", "inputs: move", "maps: copy")
    pin(checked, "rows", body)


def finish(src, checked):
    f = {n: function(src["bin-merge-finish"], n) for n in FINISH}
    helpers(f)
    writes(src["layout-merge-types"], f["plan_writes"], checked)
    assigned(src["layout-placement"], checked)
    b = blocks(f["finish_merge_dedup"])
    need(b[0], "_6 = copy (_3.1:", "_7 = copy (_3.0:", "_8 = copy (_3.2:",
         "_9 = copy (_3.3: bool)", "_10 = copy (_3.4:", "_11 = move (_3.5:", "switchInt(copy _9)")
    need(b[8], *(f"_{21+i} = {'move' if i < 13 else 'copy'} (_2.{i}:" for i in range(15)))
    need(b[13], "::None", "_47 = &_22;", "::len(move _47)")
    need(b[14], "from_elem", "(move _45, move _46)")
    need(b[27], "_69 = Vec", "::new()")
    need(b[35], "(_71 as Ok)", "_70 = move _80;", "_90 = &_69;")
    need(b[45], "(_94 as Continue)", "_93 = move _104;", "_106 = move _27;")
    need(b[55], "DeferredTables::", "scanned: copy _115, results: move _117, result_start: copy _118,",
         "deferred: copy _120, sec_out: copy _122, compact_merge_radix: copy _35", "_125 = move _105;")
    need(b[57], "_133 = &_11;", "::len(move _133)")
    need(b[58], "_136 = &_26;", "::len(move _136)")
    need(b[59], "Eq(move _140, move _141)", "switchInt(move _139)")
    need(b[60], "_146 = move _11;", "_147 = &(*_5);", "representatives: move _149, sec_out: move _150,",
         "tables: move _151, frag_table_of: move _152, storage: copy _6, compact_merge_radix: move _153")
    need(b[62], "_155 = move _93;", "_154 = (copy _145, copy _34, move _155);", "::Ok(move _154)")
    path = [(0, 0), 3, (4, 0), *range(8, 32), (32, 0), 35, *range(38, 44),
            (44, 0), 45, *range(48, 59), (59, "otherwise"), 60, *range(62, 79), 98]
    route(b, *path)
    need(b[98], "return;")
    pin(checked, "finish", *f.values())
    riscv, = re.findall(r"^const EM_RISCV: u16 = const (\d+)_u16;", src["elf-types"], re.M)
    check(riscv == "243", "RISC-V machine id")

    # Emit in the order of the normal trace. Each rule consumes one
    # specific call with its exact places. Vector/slice borrows share a
    # column. Freeze script=None, gc_sections=false and first machine=62.
    rules = {
        11: ("follows_default(copy _10)", "-- None.is_some_and does not invoke its callback."),
        12: ("name_sections(copy _37, copy _39, copy _41, move _43, copy _4)",
             """guard (pd.names.length ≤ pd.name_meta.length && pd.names.length ≤ pd.name_align.length)
  let (ids,sects) ← exhausted (List.range pd.names.length) (([] : List Nat),out)"""),
        19: ("input_sections(copy _8, copy _49, copy _51, copy _53, copy _55)",
             """let sizes := List.replicate pd.names.length (none : Option (Nat × Nat))
  guard (inputs.length ≤ pd.sec_ni.length)
  let (_secOut,_) ← exhausted (List.range inputs.length) (List.replicate inputs.length 0,sizes)"""),
        23: ("store_entry_sizes(copy _58, copy _60, copy _62)",
             "let sects ← exhausted (List.range ids.length) sects"),
        26: ("take_small_data(copy _8, copy _7, copy _65, copy _67)",
             f"let tail ← if machine == {riscv} then none else some (none : Option Unit)"),
        31: ("place_shards::<SHARDS>(copy _72, copy _74, copy _76, copy _78)",
             """let names ← exhausted (List.range ids.length) (List.replicate count (none : Option Nat))
  let (sects,behind) ← skipAbsent (sects,([] : List Unit)) names"""),
        39: ("append_tails(copy _64, copy _89, copy _91, copy _5)",
             """guard tail.isNone
  let (sects,rows) ← exhausted behind (sects,rows)"""),
        42: ("plan_writes::<SHARDS>(copy _1, move _96, copy _97, copy _99, copy _100)",
             """let streams ← skipAbsent ([] : List Unit) pd.shards
  let ends := List.replicate count 0
  let groups ← exhausted streams ([] : List Unit)"""),
        50: ("rebased_tables::<SHARDS>(copy _1, move _106, copy _107, copy _109, copy _111, copy _113)",
             "let tables ← exhausted (pd.frag_tables.zip pd.frag_table_sections) pd.frag_tables"),
        56: ("finish_tables::<SHARDS, OFFSETS>(copy _1, copy _6, move _125, copy _126, move _128, copy _129)",
             """guard (!(pd.deferred.contains true))
  let _eager := tables.map id"""),
        60: ("(move _146, move _147, move _148)",
             """guard (inputs.length == pd.representatives.length)
  let maps ← exhausted (List.range inputs.length) ([] : List Unit)
  return ⟨sects,rows,inputs,maps,pd.many_merge_frags,groups,names,ends⟩"""),
    }
    need(b[60], "MergeRows::", "::from_assigned")
    result = """
def finish_merge_dedup {S P : Type} (out : S) (rows : P) (count machine : Nat)
    (inputs : List InputId) (pd : Dedup) : Option (Finished S P) := do
"""
    for i in path:
        if i in rules:
            marker, statement = rules[i]
            need(b[i], marker)
            result += f"  -- bb{i}\n  {statement}\n"
    if checked:
        # The debug assertion calls all on the enumerated input slice.
        # Its predicate is never called in this fragment.
        result = result.replace("  let maps ←", "  let _ ← exhausted inputs.zipIdx ()\n  let maps ←")
    return result


def fields(crate, name, expected):
    # MIR numbers these public fields by declaration order. In particular,
    # a bare bool at .12 would not identify Resolution.has_common.
    source = (ROOT / f"crates/bald-{crate}/src/lib.rs").read_text()
    definition, = re.findall(r"^pub struct " + name + r"<[^>]+> \{(.*?)^\}", source, re.M | re.S)
    found = []
    for line in definition.splitlines():
        if not line.strip() or line.strip().startswith("//"):
            continue
        field = re.fullmatch(r"    pub (\w+): .+,", line)
        check(field, f"unrecognized {name} declaration: {line}")
        found.append(field[1])
        if len(found) > max(expected):
            break
    for n, field in expected.items():
        check(found[n] == field, f"{name}.{n}: expected {field}, got {found[n]}")


def caller(text, checked):
    body = function(text, "bin_finish")
    b = blocks(body)
    header = body.split("    bb0:")[0]
    for local, name in enumerate(("storage", "output_transaction", "diagnostics", "cache",
                                  "files", "dsos", "resolution", "folds", "core_options", "opts",
                                  "deletions", "outsecs", "placements", "placement_candidates",
                                  "script_plans", "merge_inputs"), 4):
        need(header, f"debug {name} => _{local};")
    for n, name in [(28, "prescanned"), (29, "relocatable"), (30, "scripted"), (302, "merge"),
                    (303, "merge_writes"), (304, "pd"), (326, "context"), (332, "many_merge_frags"),
                    (358, "common_offsets"), (359, "commons"), (360, "tls_commons"),
                    (366, "has_commons"), (383, "common_sec"), (384, "tls_common_sec")]:
        need(header, f"debug {name} => _{n};")
    need(b[0], "_4 = copy (_2.0:", "_7 = copy (_2.3:", "_8 = copy ((_2.4:", "_10 = copy (_2.5:",
         "_12 = copy (_2.7:", "_13 = copy (_2.8:", "_15 = move (_3.0:", "_16 = move (_3.1:",
         "_18 = move (_3.3:", "_19 = move (_3.4:", "_28 = move (_3.13:", "_29 = copy (_13.1:",
         "_31 = &(_13.5:", "_30 = Option::<&Sections>::is_some(move _31)")
    # Enter with the CURRENT values of _15, _16 and _18. This slice
    # makes no assertion about the intervening sorting or ARM calls.
    need(b[213], "discriminant(_28)")
    route(b, (213, 1), 215, 229)
    need(b[215], "(_28 as Some)", "_304 = move _306;")
    route(b, (213, 0), 214, *range(216, 220), (220, 0), 221, *range(223, 226),
          (226, 0), 227, 229, (230, 0), 232)
    need(b[214], "::read(copy _7)")
    need(b[216], "_312 = &_19;", "_311 =", "::deref(copy _312)")
    need(b[217], "_313 =", "::naming(copy _12)")
    need(b[218], "_309 = scan_merge_sections_dispatch(copy _1, copy _4, move _310, copy _8, copy _311, move _313)")
    need(b[221], "_307 = move _316;", "_320 = &_19;", "_319 =", "::deref(copy _320)")
    need(b[223], "_321 = move _307;", "_322 =", "::naming(copy _12)")
    need(b[224], "_318 = record_and_dedup(copy _1, copy _4, copy _7, copy _8, copy _319, move _321, move _322)")
    need(b[227], "_304 = move _325;")
    need(b[229], "_327 =", "::naming(copy _12)")
    need(b[230], "_328 = copy (_13.16: bool)", "_329 = copy (_13.5:", "_330 = move _19;",
         "_326 = MergeDedupContext", "naming: move _327, storage: copy _4, files: copy _8,",
         "gc_sections: move _328, script: move _329, merge_inputs: move _330", "discriminant(_304)")
    for i, result, flow, success in [(219, 309, 308, 316), (225, 318, 317, 325),
                                     (234, 338, 337, 346), (239, 349, 348, 357)]:
        need(b[i], f"_{flow} =", f"as Try>::branch(move _{result})")
        need(b[i+1], f"discriminant(_{flow})")
        need(b[i+2], f"_{success} = move ((_{flow} as Continue).0:")
        need(b[edge(b, i+1, 1)], f"(_{flow} as Break)", "::from_residual(")
    sizes = []
    for tag, kind, i, arg in [(0, "Small", 233, 339), (1, "Large", 238, 350)]:
        dest = edge(b, 230, tag)
        route(b, dest, i, i+1, (i+2, 0), i+3, 243)
        need(b[dest], f"(_304 as {kind})", f"_{arg} = move _{arg-3};", f"_{arg+1} = move _326;",
             f"_{arg+2} = &mut _15;", f"_{arg+4} = &mut _16;", f"_{arg+3} =", f"deref_mut(copy _{arg+4})")
        (n, offsets), = re.findall(r"finish_merge_dedup::<(\d+), (\d+)>", b[i])
        check(int(offsets) == int(n)+1 and int(n) == 16*(tag+1), kind)
        sizes.append(n)
        need(b[i], f"_{arg-1} = finish_merge_dedup", f"(copy _1, move _{arg}, move _{arg+1}, copy _{arg+2}, copy _{arg+3})")
        need(b[i+3], f"_334 = move _{arg+7};")
    need(b[243], "_331 = move (_334.0:", "_332 = copy (_334.1: bool);", "_333 = move (_334.2:",
         "_302 = copy _331;", "_303 = copy _333;", "_358 = Vec::<(GlobalId, u64)>::new()")
    pin(checked, "caller", header, b[0], *(b[i] for i in [*range(213, 271), 282, 352, 353, 393]))
    small, large = sizes
    return commons(b) + f"""
def prepare (inputs : List InputId) (pre : Option (Bool × Dedup)) : Option (Bool × Dedup) :=
  match pre with
  | none => scan_dedup inputs
  | some pd => some pd

def prescanned (pre : Option Bool) :=
  pre.map fun large => (large,emptyDedup (if large then {large} else {small}))

/-- The normal return edge of each instantiation rejoins at bb243.
Out-of-projection paths are represented by none, including live COMMON. -/
def bin_finish {{S P : Type}} (out : S) (rows : P) (count : Nat) (pre : Option (Bool × Dedup))
    (forceCommon : Bool) (inputs : List InputId) (hasCommon : Bool) (plans : List Unit) :
    Option (Stage S P) := do
  let (large,pd) ← prepare inputs pre
  let shards := if large then {large} else {small}
  guard (pd.shards.length == shards)
  let m ← finish_merge_dedup out rows count 62 inputs pd
  common m false forceCommon hasCommon plans

def run {{S P : Type}} (out : S) (rows : P) (count : Nat) (pre : Option Bool) :=
  bin_finish out rows count (prescanned pre)
"""


def commons(b):
    # Translate the short circuit from its actual destinations. The
    # definitions call consumes resolution and is beyond our fragment.
    route(b, 243, (244, 0), (246, 0), 248, 249, 250, 251, (252, "otherwise"), 253, 255,
          (256, 0), (263, 0), *range(264, 270), (270, 0), (282, 0), 352, (353, "otherwise"), 393)
    need(b[247], "_361 = definitions(copy _1, copy _10)")
    need(b[244], "switchInt(copy _29)")
    need(b[245], "_362 = copy (_13.17: bool)", "switchInt(move _362)")
    need(b[246], "_363 = copy ((*_10).12: bool)", "switchInt(move _363)")
    for i in [248, 249]:
        need(b[i], f"_{i+116} = Vec::<(GlobalId, u64, u64)>::new()")
    need(b[250], "_361 = (move _364, move _365)")
    need(b[251], "_359 = move (_361.0:", "_360 = move (_361.1:", "_368 = &_359;", "::is_empty(move _368)")
    need(b[253], "_370 = &_360;", "::is_empty(move _370)")
    route(b, (252, 0), 254, 256)
    need(b[254], "_366 = const true;")
    need(b[255], "_366 = Not(move _369);")
    for i, n in [(256, 371), (282, 406)]:
        need(b[i], f"_{n} = copy _366;", f"switchInt(move _{n})")
    need(b[263], "_383 = Option::<OutputSectionId>::None;", "_384 = Option::<OutputSectionId>::None;",
         "_385 = copy ((*_10).12: bool)", "switchInt(move _385)")
    need(b[264], "_390 = &mut _18;", "deref_mut(move _390)")
    need(b[265], "::iter_mut(copy _389)")
    need(b[266], "::filter::", "(move _388,")
    need(b[267], "::into_iter(move _387)")
    need(b[268], "_391 = move _386;")
    need(b[269], "_393 = &mut _391;", "::next(copy _393)")
    need(b[270], "discriminant(_392)")
    need(b[352], "_536 = &_360;", "::is_empty(move _536)")
    need(b[353], "switchInt(move _535)")
    need(b[393], "switchInt(copy _30)")
    expr = {247: "none", 248: "some ([],[])"}
    for i, test in [(246, "hasCommon"), (245, "forceCommon"), (244, "relocatable")]:
        expr[i] = f"(if {test} then {expr[edge(b, i, 'otherwise')]} else {expr[edge(b, i, 0)]})"
    return f"""
abbrev Definitions := List (Nat × Nat × Nat)

def choose (relocatable forceCommon hasCommon : Bool) : Option (Definitions × Definitions) :=
  {expr[244]}

def common {{S P : Type}} (m : Finished S P) (relocatable forceCommon hasCommon : Bool)
    (plans : List Unit) : Option (Stage S P) := do
  let offsets := []
  let (ordinary,tls) ← choose relocatable forceCommon hasCommon
  let live := if ordinary.isEmpty then !tls.isEmpty else true
  if live then return ← none
  let sec := none
  let tlsSec := none
  let plans ← if hasCommon then some plans else exhausted plans plans
  if live then return ← none
  if !tls.isEmpty then return ← none
  return ⟨m.sections,m.rows,(m.inputs,m.maps),m.many,m.groups,offsets,ordinary,tls,
    sec,tlsSec,plans,m.names,m.ends⟩
"""


def scan_args(src, checked):
    return (src["bin-merge-scan"], src["bin-merge-dedup"], src["policy"], checked,
            src["layout-bin-merge-core"], src["layout-bin-merge-shard"], src["layout-bin-merge-names"])


def translate(src, checked):
    import pc_combine_scan

    fields("layout-bin", "BinFinishOptions", {1: "relocatable", 5: "script", 16: "gc_sections", 17: "force_common"})
    fields("resolve-types", "Resolution", {12: "has_common"})
    fields("layout-bin-types", "BinCore", {0: "outsecs", 1: "placements", 3: "script_plans",
                                           4: "merge_inputs", 13: "prescanned"})
    return ("import DriverPcCombineLoops\nnamespace DriverPcCombine\n" +
            pc_combine_scan.translate(*scan_args(src, checked)) + finish(src, checked) +
            caller(src["bin"], checked) + "\nend DriverPcCombine\n")


def controls(src, checked):
    import pc_combine_scan

    pc_combine_scan.controls(*scan_args(src, checked))

    def reject(name, old, new, crate="bin-merge-finish"):
        text = src[crate]
        body = function(text, name)
        check(body.count(old) == 1, f"stale mutation: {old}")
        mutant = src | {crate: text.replace(body, body.replace(old, new), 1)}
        try:
            if crate == "bin":
                caller(mutant[crate], checked)
            else:
                finish(mutant, checked)
        except ValueError:
            return
        raise ValueError(f"accepted mutation: {new}")

    def change(old, new):
        reject("bin_finish", old, new, "bin")

    change("0: bb214, 1: bb215", "0: bb215, 1: bb214")
    change("copy _4, move _310, copy _8", "copy _4, move _310, copy _9")
    change("_320 = &_19;", "_320 = &_18;")
    change("move _321, move _322", "move _316, move _322")
    change("gc_sections: move _328", "gc_sections: move _329")
    change("merge_inputs: move _330", "merge_inputs: move _19")
    change("finish_merge_dedup::<16, 17>", "finish_merge_dedup::<32, 33>")
    change("_354 = &mut _16;", "_354 = &mut _18;")
    change("_341 = &mut _15;", "_341 = &mut _16;")
    change("0: bb236, 1: bb237", "0: bb237, 1: bb236")
    change("_332 = copy (_334.1: bool);", "_332 = const false;")
    change("_303 = copy _333;", "_303 = copy _331;")
    change("_362 = copy (_13.17: bool);", "_362 = copy (_13.16: bool);")
    change("_363 = copy ((*_10).12: bool);", "_363 = const true;")
    change("0: bb248, otherwise: bb247", "0: bb247, otherwise: bb248")
    change("_370 = &_360;", "_370 = &_359;")
    change("_366 = Not(move _369);", "_366 = move _369;")
    change("_384 = Option::<OutputSectionId>::None;", "_384 = copy _383;")
    change("_390 = &mut _18;", "_390 = &mut _16;")
    change("0: bb282, 1: bb271", "0: bb271, 1: bb282")
    change("0: bb352, otherwise: bb283", "0: bb283, otherwise: bb352")
    change("0: bb354, otherwise: bb393", "0: bb393, otherwise: bb354")
    reject("name_sections", "end: move _19", "end: const 1_usize")
    reject("input_sections", "end: move _14", "end: const 1_usize")
    reject("store_entry_sizes", "0: bb6, 1: bb5", "0: bb5, 1: bb6")
    reject("take_small_data::{closure#0}", "Eq(move _3,", "Ne(move _3,")
    reject("names_of_outputs", "move _4, copy _2", "move _4, const 0_usize")
    reject("place_names", "1: bb8, 0: bb2", "1: bb2, 0: bb8")
    reject("append_tails", "1: bb1, 0: bb2", "1: bb2, 0: bb1")
    reject("plan_writes", "1: bb11, 0: bb47", "1: bb47, 0: bb11")
    reject("finish_tables", "0: bb3, otherwise: bb2", "0: bb2, otherwise: bb3")
    reject("finish_merge_dedup", "copy _91, copy _5", "copy _91, copy _4")
    reject("finish_merge_dedup", "Eq(move _140, move _141)", "Eq(move _140, move _140)")
    reject("finish_merge_dedup", "copy _145, copy _34", "copy _145, const false")
    reject(ROWS, "start: const 0_usize", "start: const 1_usize", "layout-placement")
    reject(WRITER + "push_all_rebased", "move _11, const 0_u32", "move _11, const 1_u32", "layout-merge-types")


PACKAGES = {
    "bin": "layout-bin",
    "bin-merge-finish": "layout-bin-merge-finish",
    "layout-merge-types": "layout-merge-types",
    "layout-placement": "layout-placement",
    "elf-types": "elf-types",
    "bin-merge-scan": "layout-bin-merge-scan",
    "bin-merge-dedup": "layout-bin-merge-dedup",
    "policy": "performance-policy",
    "layout-bin-merge-core": "layout-bin-merge-core",
    "layout-bin-merge-shard": "layout-bin-merge-shard",
    "layout-bin-merge-names": "layout-bin-merge-names",
}


def extract(folder, checked):
    os.environ.pop("BALD_MIR_DIR", None)
    flag = str(checked).lower()
    os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
    src = {}
    for key, package in PACKAGES.items():
        path = folder / (key + ".mir")
        emit_mir("bald-" + package, path)
        src[key] = path.read_text()
    code = translate(src, checked)
    controls(src, checked)
    (folder / "DriverPcCombineMir.lean").write_text(code)
    print(f"{folder.name}: typed MIR and rejection controls passed", flush=True)


def verify(folder, hosts=None, libs=None):
    paths = [str(folder)]
    modules = ["Loops", "Mir", "", "Controls"]
    expected = {"absent", "scan_call", "dedup_empty", "finish_empty", "common_empty",
                "selected", "combine", "preserved", "on_return", "rejects", "inconsistent", "forwarded"}
    if hosts:
        paths += [str(hosts / folder.name / "proofs"), str(hosts / "elf/reference"), libs]
        modules += ["PairInput", "Pair"]
        expected.update({"no_candidates", "pc_inputs", "raw_rejects", "pair", "pc_pair"})
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    audited = set()
    for suffix in modules:
        name = "DriverPcCombine" + suffix
        path = folder / (name + ".lean")
        if suffix != "Mir":
            source = HERE / "aeneas" if suffix.startswith("Pair") else HERE
            path.write_text((source / path.name).read_text())
        print(f"{folder.name}: {name}", flush=True)
        done = subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", path.name],
                              cwd=folder, env=env, stdout=subprocess.PIPE, text=True)
        print(done.stdout, end="", flush=True)
        done.check_returncode()
        for lemma, axioms in re.findall(r"^'DriverPcCombine\.(\w+)' (?:does not depend on any axioms|"
                                        r"depends on axioms: \[(.*?)\])$", done.stdout, re.M):
            check(not axioms or set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, lemma)
            audited.add(lemma)
    check(audited == expected, f"axiom audit mismatch: {audited ^ expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="new output directory")
    scope = parser.add_mutually_exclusive_group(required=True)
    scope.add_argument("--mir-only", action="store_true")
    scope.add_argument("--hosts", type=Path)
    parser.add_argument("--fork", type=Path)
    args = parser.parse_args()
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True)
    check("commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a" in version
          and "host: x86_64-unknown-linux-gnu" in version, "expected pinned x86-64 rustc")
    hosts = libs = None
    if args.hosts:
        if not args.fork:
            parser.error("--hosts requires --fork")
        hosts = args.hosts.resolve()
        fork = args.fork.resolve()
        subprocess.run([ROOT / "scripts/check-aeneas-build.sh", fork], check=True)
        libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=fork / "backends/lean", text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        out = args.keep.resolve() if args.keep else Path(tmp)
        for mode in ("checked", "unchecked"):
            folder = out / mode
            folder.mkdir(parents=True)
            extract(folder, mode == "checked")
            verify(folder, hosts, libs)


if __name__ == "__main__":
    main()
