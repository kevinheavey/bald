"""Extract the scriptless GNU retention path from pinned dev MIR.

Run python3 verification/driver_pc_retention.py with pinned Lean and Rust.
The slice starts at prepare's plan_sections_with_pool call. It tracks the
returned named vector until drop_empty_sections. The dynamic and EH options
are inputs at the final two marking tests (after script_hosts etc.). It does
not derive these options, the section table/order, or the driver's flags.
Project one application of the callback passed to drop_empty for a valid
ID after the all-nonempty fast path has failed. The argument name is the
bytes of the output at that ID. fed is the thunk's first vector, queried
at that same ID with the missing-slot default. For nonspecial names the
path never evaluates it. Unsupported arms give none, not a Rust failure.
Trust rustc, normal moves and drops, indexing and standard library Vec,
Option, Try, iterator, Fn, Cell and OnceCell semantics. Assume normal
completion of unrelated calls between the named producer and its uses.
"""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from driver_eager_population import PathCheck, blocks, function, location
from prepare_loaded import layout
from proof_mir import ROOT, check, emit_mir


def unique(items, what):
    items = list(items)
    check(len(items) == 1, f"expected one {what}, saw {len(items)}")
    return items[0]


def option_sources():
    """Source spelling checks only. No MIR claim about constructing the flags."""
    def source(crate):
        return " ".join((ROOT / f"crates/bald-{crate}/src/lib.rs").read_text().split())

    src = source("elf-link-options")
    for constructor, assignment in [
        ("let sections = SectionOptions", "emit_relocs: args.elf.optimization.emit_relocs,"),
        ("let dynamic = DynamicOptions", "lld_exports: args.elf.linking.ld_lld,"),
        ("let script = ScriptOptions", "sections: args.elf.script.script_sections.as_deref(),"),
    ]:
        start = src.index(constructor + " {")
        check(assignment in src[start:src.index(" };", start)], assignment)
    src = source("layout-build-options")
    start = src.index("sections: bald_layout_assign_sections::SectionOptions {")
    check("lld: opts.dynamic.lld_exports, relro: opts.dynamic.relro, emit_relocs: opts.sections.emit_relocs, "
          "script: opts.script.sections," in src[start:src.index("orphan_diagnostics:", start)], "section flags")
    src = source("layout-assign")
    check("use bald_layout_assign_link_order::prepare;" in src and
          "prepare( par, diagnostics, storage, files, resolution, bin, shape, options.sections," in src, "assign")
    src = source("layout-assign-link-order")
    check("use bald_layout_assign_sections::{SectionOptions, prepare as prepare_once};" in src and
          src.count("prepare_once(") == 3 and
          src.count("prepare_once(par, diagnostics, files, resolution, bin, shape, options,") == 2 and
          "prepare_once( par, diagnostics, files, resolution, bin.duplicate(par, storage), shape.clone(), options,"
          in src, "link-order options")


def declarations():
    option_sources()
    for crate, name, fields in [
        ("layout-merge-types", "OutputSection", {0: "name", 5: "size"}),
        ("layout-assign-sections", "SectionOptions", {5: "lld", 7: "emit_relocs", 8: "script"}),
        ("layout-dyn", "DynShape", {6: "dyn_info", 9: "eh_sec"}),
    ]:
        actual = layout(crate, "struct", name)
        for index, field in fields.items():
            check(actual[index] == field, f"{name}.{index}")
    # rustc may shorten paths to leaf names.
    src = (ROOT / "crates/bald-layout-assign-sections/src/lib.rs").read_text()
    for call in ["bald_layout_emit_relocs::plan_sections_with_pool(",
                 "bald_layout_segments::drop_empty_sections(", "bald_layout_segment_numbers::renumber_segments(",
                 "use bald_layout_script_order::fed_sections;", "script::kept_backend_inputs("]:
        check(src.count(call) == 1, call)
    src = (ROOT / "crates/bald-layout-segments/src/lib.rs").read_text()
    check(src.count("bald_layout_segment_numbers::drop_empty(") == 1, "drop_empty callee")


def accepted_names(code, start, name, yes, no):
    """Decode rustc's length tests and byte tries. Each otherwise edge at a
    byte must reject. Each success must constrain every byte exactly once."""
    words = []
    lengths = set()

    def visit(pc, size, prefix):
        if pc == yes:
            check(len(prefix) == size, "short byte match")
            words.append(prefix)
            return
        check(len(prefix) < size, "byte match past end")
        match = re.fullmatch(r"switchInt\(copy \(\*" + name + r"\)\[(\d+) of (\d+)\]\) -> "
                             r"\[((?:\d+: bb\d+, )+)otherwise: bb(\d+)\];", code[pc])
        check(match and int(match[1]) == len(prefix) and int(match[2]) == size
              and match[4] == no, f"byte test bb{pc}: {code[pc]}")
        edges = re.findall(r"(\d+): bb(\d+)", match[3])
        check(len({byte for byte, _ in edges}) == len(edges), "duplicate byte")
        for byte, dest in edges:
            check(int(byte) <= 255, "byte range")
            visit(dest, size, prefix + [int(byte)])

    pc = start
    while pc != no:
        match = re.fullmatch(r"(_\d+) = PtrMetadata\(copy " + name + r"\); "
                             r"(_\d+) = Eq\(copy \1, const (\d+)_usize\); "
                             r"switchInt\(move \2\) -> \[0: bb(\d+), otherwise: bb(\d+)\];", code[pc])
        check(match and match[3] not in lengths, f"length test bb{pc}: {code[pc]}")
        lengths.add(match[3])
        visit(match[5], int(match[3]), [])
        pc = match[4]
    check(words, "no recognized lengths")
    return words


def project_plan(mir):
    p = PathCheck(function(mir, "plan_sections_with_pool"))
    p.branch("@f = const false; @g = const false; @enabled = copy (_2.0: bool); @lld = copy (_2.1: bool); "
             "@deletions = copy (_7.0: ~); @folded = copy (_7.1: ~); @eh = copy (_7.2: ~); "
             "switchInt(copy @enabled)", "0", "emitRelocs")
    p.call("@plans = Vec::<OutputRelocationPlan>::new()")
    p.call("@marks = Vec::<bool>::new()")
    p.go("@pair = (move @plans, move @marks); "
         "_0 = Result::<(Vec<OutputRelocationPlan>, Vec<bool>), anyhow::Error>::Ok(move @pair)")
    p.call("drop(_9)")
    p.read("return;")
    p.emit("pure []")
    return "\n".join(p.lines)


def sub(mir, n):
    return function(mir, f"drop_empty_sections::{{closure#{n}}}")


def nested(mir, n):
    return function(mir, f"drop_empty_sections::{{closure#{n}}}::{{closure#0}}")


def captures(mir):
    # The early return skips the entire retain pass iff every size is nonzero.
    nonempty, fed, replacing, kept, callback = (location(sub(mir, i)) for i in range(5))
    p = PathCheck(function(mir, "drop_empty_sections"))
    p.call("@flag = const false; @flag = const true; @v = &(*_2); "
           "@ids = <Vec<OutputSectionId> as Deref>::deref(move @v)")
    p.call("@iter = core::slice::<impl [OutputSectionId]>::iter(copy @ids)")
    p.call(f"@it = &mut @iter; @pred = {nonempty} {{ outsecs: copy _1 }}; "
           f"@all = <std::slice::Iter<'_, OutputSectionId> as Iterator>::all::<{nonempty}>(move @it, move @pred)")
    slow, fast = p.read("switchInt(move @all) -> [0: BB, otherwise: BB];")
    p.pc = fast
    p.call("drop(_7)")
    p.call("drop(_6)")
    p.read("return;")
    p.pc = slow
    p.call("@cell = OnceCell::<(Vec<bool>, Vec<bool>)>::new()")
    p.call("@flag = const false; @f = move _7; @opt = Option::<impl FnOnce() -> (Vec<bool>, Vec<bool>)>::Some(move @f); "
           "@slot = Cell::<Option<impl FnOnce() -> (Vec<bool>, Vec<bool>)>>::new(move @opt)")
    p.call("@rc = &@cell; @rf = &@slot; @lazy = " + fed + " { fed_cell: move @rc, fed_fn: move @rf }; "
           "@empty = <Retention as std::default::Default>::default()")
    p.call(f"@rep = Option::<&Sections>::filter::<{replacing}>(copy _3, const ZeroSized: {replacing})")
    p.call("@a = &@lazy; @b = &_3; @c = &_5; @d = &@empty; @e = &@rep; @g = &_6; "
           f"@kept = {kept} {{ outsecs: copy _1, fed: move @a, script: move @b, keep_inputs: move @c, "
           "empty_retention: move @d, replacing: move @e, provided: move @g }; "
           f"@k = &@kept; @cb = {callback} {{ named: copy _4, kept: move @k }}; "
           f"@drop = drop_empty::<{callback}>(copy _1, copy _2, move @cb)")
    for var in ["@empty", "@slot", "@cell", "_6"]:
        p.call(f"drop({var})")
    p.read("return;")
    p = PathCheck(sub(mir, 0))
    p.call("@xs = no_retag copy ((*_1).0: ~); @id = copy (*_2); "
           "@o = <[bald_layout_merge_types::OutputSection] as Index<OutputSectionId>>::index(copy @xs, move @id)")
    p.read("@size = copy ((*@o).5: u64); _0 = Ne(move @size, const 0_u64); return;")


def lazy_input(mir):
    init = location(nested(mir, 1))
    fed = location(sub(mir, 1))
    p = PathCheck(sub(mir, 1))
    p.call("@cell = no_retag copy ((*_1).0: ~); @slot = no_retag copy ((*_1).1: ~); "
           f"@init = {init} {{ fed_fn: copy @slot }}; "
           f"_0 = OnceCell::<(Vec<bool>, Vec<bool>)>::get_or_init::<{init}>(copy @cell, move @init)")
    p.read("return;")
    p = PathCheck(nested(mir, 1))
    p.call("@slot = no_retag copy (_1.0: ~); @opt = Cell::<Option<impl FnOnce() -> (Vec<bool>, Vec<bool>)>>::take(copy @slot)")
    p.call('@msg = const "computed once"; @f = Option::<impl FnOnce() -> (Vec<bool>, Vec<bool>)>::expect(move @opt, move @msg)')
    p.call("_0 = <impl FnOnce() -> (Vec<bool>, Vec<bool>) as FnOnce<()>>::call_once(move @f, const ())")
    p.read("return;")
    p = PathCheck(nested(mir, 3))
    p.call(f"@f = no_retag copy ((*_1).0: &{fed}); @pair = <{fed} as Fn<()>>::call(copy @f, const ())")
    p.call("@v = &((*@pair).0: std::vec::Vec<bool>); @xs = <Vec<bool> as Deref>::deref(move @v)")
    p.call("@rid = no_retag copy ((*_1).1: &bald_layout_merge_types::OutputSectionId); "
           "@id = copy (*@rid); @i = OutputSectionId::index(move @id)")
    p.call("@opt = core::slice::<impl [bool]>::get::<usize>(copy @xs, move @i)")
    p.call("@bit = Option::<&bool>::copied(move @opt)")
    p.call("_0 = Option::<bool>::unwrap_or(move @bit, const false)")
    p.read("return;")


def project_kept(mir):
    captures(mir)
    lazy_input(mir)
    fed, inputs = location(sub(mir, 1)), location(nested(mir, 3))
    p = PathCheck(sub(mir, 3))
    p.call("@xs = no_retag copy ((*_1).0: ~); "
           "@o = <[bald_layout_merge_types::OutputSection] as Index<OutputSectionId>>::index(copy @xs, copy _2)")
    p.call(f"@fed = no_retag copy ((*_1).1: &{fed}); @id = &_2; @inputs = {inputs} {{ fed: copy @fed, s: move @id }}; "
           "@s = no_retag copy ((*_1).2: ~); @script = copy (*@s); "
           "@ins = Option::<&Sections>::filter::<~>(move @script, const ZeroSized: ~)")
    p.call("@descr = ~ { o: copy @o }; "
           "@inserted = Option::<&Sections>::and_then::<&bald_script_sections::OutputSection, ~>(move @ins, move @descr)")
    p.call("@keep = Option::<&bald_script_sections::OutputSection>::is_some_and::<~>(move @inserted, const ZeroSized: ~)")
    # None.filter(...).and_then(...).is_some_and(...) is false.
    p.emit("guard (!hasScript)")
    p.branch("switchInt(copy @keep)", "0")
    p.branch("@k = no_retag copy ((*_1).3: &bool); @keepInputs = copy (*@k); "
             "switchInt(move @keepInputs)", "0", "keepInputs")
    # replacing is also None by the captured filter.
    p.call("@r = no_retag copy ((*_1).5: ~); @rep = copy (*@r); @desc = ~ { o: copy @o }; "
           "@cmd = Option::<&Sections>::and_then::<&bald_script_sections::OutputSection, ~>(move @rep, move @desc)")
    p.branch("@tag = discriminant(@cmd); switchInt(move @tag)", "0", cases="0: BB, 1: BB, otherwise: BB")
    p.call("@r2 = no_retag copy ((*_1).5: ~); @has = Option::<&Sections>::is_some(copy @r2)")
    p.branch("switchInt(move @has)", "0")
    p.call("@boxed = &((*@o).0: std::boxed::Box<[u8]>); @name = <Box<[u8]> as AsRef<[u8]>>::as_ref(move @boxed)")
    # The byte trie can have many predecessors for each boolean terminal.
    start = p.pc

    def terminal(value):
        return unique((i for i, t in p.code.items() if re.fullmatch(
            r"_(?!0\b)\d+ = const " + value + r"; goto -> bb\d+;", t)), "name terminal")

    yes, no = terminal("true"), terminal("false")
    words = accepted_names(p.code, start, p.locals["name"], yes, no)
    p.pc = yes
    p.go("@match = const true")
    join = p.pc
    p.pc = no
    p.go("@match = const false")
    check(p.pc == join, "name join")
    other, special = p.read("switchInt(move @match) -> [0: BB, otherwise: BB];")
    p.pc = other
    p.go("_0 = const false")
    p.read("return;")
    p.pc = special
    p.call(f"@arg = &@inputs; _0 = <{inputs} as Fn<()>>::call(move @arg, const ())")
    p.read("return;")
    tests = " ||\n    ".join(f"name == {word}" for word in words)
    p.emit("pure ((" + tests + ") && fed ())")
    return "\n".join(p.lines)


def project_callback(mir):
    kept = location(sub(mir, 3))
    p = PathCheck(sub(mir, 4))
    p.call("@named = no_retag copy ((*_1).0: &[bool]); @i = OutputSectionId::index(copy _2)")
    p.call("@mark = core::slice::<impl [bool]>::get::<usize>(copy @named, move @i)")
    p.call("@copied = Option::<&bool>::copied(move @mark)")
    p.call("@b = Option::<bool>::unwrap_or(move @copied, const false)")
    miss, hit = p.read("switchInt(move @b) -> [0: BB, otherwise: BB];")
    p.pc = hit
    p.go("_0 = const true")
    p.read("return;")
    p.pc = miss
    p.call(f"@k = no_retag copy ((*_1).1: &{kept}); @arg = (copy _2,); "
           f"_0 = <{kept} as Fn<(OutputSectionId,)>>::call(copy @k, move @arg)")
    p.read("return;")
    return """  if (marks[index]?).getD false then some true
  else kept hasScript keepInputs name fed"""


def debug(body, name):
    return unique(re.findall(r"^ +debug " + name + r" => (_\d+);$", body, re.M), name)


def normal_slice(code, start, stop):
    """All normal successors, ignoring calls that do not reach the cut.
    Stop immediately before the marking tests. Reject any escape or change
    of the named vector, including through a reference on an earlier branch."""
    seen = set()
    todo = [start]
    while todo:
        pc = todo.pop()
        if pc in seen or pc == stop:
            continue
        seen.add(pc)
        normal = code[pc].split(", unwind")[0]
        todo.extend(re.findall(r"\bbb(\d+)\b", normal))
    return seen


def check_thunk(body):
    p = PathCheck(body)
    p.call("@v = no_retag copy (_1.0: ~); @out = <Vec<bald_layout_merge_types::OutputSection> as Deref>::deref(copy @v)")
    p.call("@w = no_retag copy (_1.1: ~); @placements = <Vec<&mut [Placement]> as Deref>::deref(copy @w)")
    p.call("@fed = fed_sections(copy @out, copy @placements)")
    p.call("@u = no_retag copy (_1.0: ~); @out2 = <Vec<bald_layout_merge_types::OutputSection> as Deref>::deref(copy @u)")
    p.call("@a = no_retag copy (_1.2: ~); @arch = copy (*@a); @s = no_retag copy (_1.3: ~); "
           "@script = copy (*@s); @r = no_retag copy (_1.4: ~); @plans = <Vec<ScriptSecPlan> as Deref>::deref(copy @r)")
    p.call("@backend = kept_backend_inputs(copy @out2, move @arch, move @script, copy @plans)")
    p.read("_0 = (move @fed, move @backend); return;")


def project_marks(mir):
    body = function(mir, "prepare")
    code = blocks(body)
    names = ("par files resolution opts deletions folded shape arch placements script_plans "
             "dyn_info eh_sec emit_reloc_secs named order numbered")
    ids = {name: debug(body, name) for name in names.split()}
    for name, index in (("outsecs", 1), ("segments", 1), ("eh", 0)):
        matches = re.findall(r"^ +debug " + name + r" => (_\d+);$", body, re.M)
        check(len(matches) == 2, name)
        ids[name] = matches[index]
    check(f"{ids['dyn_info']} = move ({ids['shape']}.6:" in body and
          f"{ids['eh_sec']} = copy ({ids['shape']}.9:" in body, "shape fields")
    start = unique((i for i, t in code.items() if f"copy ({ids['opts']}.7: bool)" in t), "emit_relocs")
    p = PathCheck(body, start, ids)
    p.call("@pool = Option::<&Par>::Some(copy @par); @emit = copy (@opts.7: bool); "
           "@lld = copy (@opts.5: bool); @flags = (move @emit, move @lld); @r = &@placements; "
           "@pl = <Vec<&mut [Placement]> as Deref>::deref(copy @r)")
    p.call("@out = &mut @outsecs; @sec = copy @eh_sec; @frames = &@eh; @info = (move @sec, copy @frames); "
           "@args = (copy @deletions, copy @folded, move @info); @s = &@script_plans; "
           "@plans = <Vec<ScriptSecPlan> as Deref>::deref(copy @s)")
    p.call("@l = &(@opts.5: bool); @sc = &(@opts.8: ~); @closure = ~ { opts__lld: move @l, opts__script: move @sc }; "
           "@result = plan_sections_with_pool::<~>(move @pool, move @flags, copy @arch, copy @files, "
           "copy @pl, copy @out, move @args, copy @plans, move @closure)")
    p.success("result", "flow", "disc", "(Vec<OutputRelocationPlan>, Vec<bool>)")
    extract = p.pc
    p.call("@pair = move ((@flow as Continue).0: ~); @flag = const true; @emit_reloc_secs = copy (@pair.0: ~); "
           "@named = copy (@pair.1: std::vec::Vec<bool>); @image = no_retag copy (@opts.0: ~); "
           "@control = no_retag copy ((*@image).32: ~); @script = copy (@opts.8: ~); "
           "@test = Option::<&Sections>::is_some_and::<~>(move @script, const ZeroSized: ~)")
    p.emit("let marks ← plan emitRelocs")

    marking = unique((i for i, t in code.items() if "Option::<DynInfo>::as_ref" in t and
                      "Option::<&DynInfo>::filter::<" in code[re.search(r"return: bb(\d+)", t)[1]]), "dynamic guard")
    drop = unique((i for i, t in code.items() if "drop_empty_sections::<" in t), "drop call")
    for cut in (start, extract, marking):
        check(drop not in normal_slice(code, "0", cut), f"bypassed bb{cut}")
    for i in normal_slice(code, p.pc, marking):
        t = code[i]
        if t.startswith(f"drop({ids['named']}) ->"):
            check(marking not in normal_slice(code, i, None), "dropped named before marking")
        else:
            for name in ("named", "pair"):
                check(not re.search(r"\b" + ids[name] + r"\b", t), f"{name} used in bb{i}")
    # Both Option::filter calls preserve None independently of their predicates.
    p.pc = marking
    p.call("@dyn = &@dyn_info; @ref = Option::<DynInfo>::as_ref(move @dyn)")
    p.call("@filtered = Option::<&DynInfo>::filter::<~>(move @ref, const ZeroSized: ~)")
    p.branch("@d = discriminant(@filtered); switchInt(move @d)", "0", "hasDynamic", "1: BB, 0: BB, otherwise: BB")
    p.call("@ehid = copy @eh_sec; @sections = &@outsecs; @filter = ~ { outsecs: move @sections }; "
           "@ehopt = Option::<OutputSectionId>::filter::<~>(move @ehid, move @filter)")
    p.branch("@e = discriminant(@ehopt); switchInt(move @e)", "0", "hasEh", "1: BB, 0: BB, otherwise: BB")
    p.call("@before = &@order; @numbered = <Vec<OutputSectionId> as Clone>::clone(move @before)")
    p.call("@table = &@outsecs; @xs = <Vec<bald_layout_merge_types::OutputSection> as Deref>::deref(copy @table)")
    p.call("@ids = &mut @order; @script2 = copy (@opts.8: ~); @marks = &@named; "
           "@bits = <Vec<bool> as Deref>::deref(copy @marks)")
    provided = location(function(mir, "prepare::{closure#58}"))
    thunk = function(mir, "prepare::{closure#59}")
    check_thunk(thunk)
    fed = location(thunk)
    p.call(f"@keep = copy (@opts.5: bool); @provided = {provided} {{ resolution: copy @resolution }}; "
           "@o = &@outsecs; @place = &@placements; @a = &@arch; @script3 = &(@opts.8: ~); @sp = &@script_plans; "
           f"@fed = {fed} {{ outsecs: move @o, placements: move @place, arch: move @a, "
           "opts__script: move @script3, script_plans: move @sp }; "
           f"@drop = drop_empty_sections::<{provided}, {fed}>(copy @xs, copy @ids, move @script2, "
           "copy @bits, move @keep, move @provided, move @fed)")
    p.call("@segs = &mut @segments; @mut = <Vec<Segment> as DerefMut>::deref_mut(copy @segs)")
    p.call("@old = &@numbered; @oldIds = <Vec<OutputSectionId> as Deref>::deref(copy @old)")
    p.call("@new = &@order; @newIds = <Vec<OutputSectionId> as Deref>::deref(copy @new)")
    p.call("@renumber = renumber_segments(copy @mut, copy @oldIds, copy @newIds)")
    p.emit("pure marks")
    return "\n".join(p.lines)


def assignment_controls(assign):
    opts = debug(function(assign, "prepare"), "opts")
    for token in (f"copy ({opts}.7: bool)", "drop_empty_sections::<", "renumber_segments(",
                  "Option::<&DynInfo>::filter", "Option::<OutputSectionId>::filter"):
        reject(project_marks, assign, "prepare", token, "changed")
    reject(project_marks, assign, "prepare::{closure#59}", "fed_sections(", "changed(")


def project(segments, emit, assign):
    return f"""import Std

/-! Projected by verification/driver_pc_retention.py. The arguments at the
prepare cut are emit_relocs, dynamic and EH presence at the marking guards,
script presence and lld. The identified section and its index must correspond.
The fed thunk stands for the selected bit of fed_sections, with missing bits
false. None marks paths not taken in this projection. -/
namespace DriverPcRetention.Mir

def plan (emitRelocs : Bool) : Option (List Bool) := do
{project_plan(emit)}

def named (emitRelocs hasDynamic hasEh : Bool) : Option (List Bool) := do
{project_marks(assign)}

def enters (orderedSizes : List Nat) : Bool :=
  !(orderedSizes.all (fun n => n != 0))

def kept (hasScript keepInputs : Bool) (name : List Nat) (fed : Unit → Bool) : Option Bool := do
{project_kept(segments)}

def callback (hasScript keepInputs : Bool) (marks : List Bool) (index : Nat)
    (name : List Nat) (fed : Unit → Bool) : Option Bool :=
{project_callback(segments)}

def caller (emitRelocs hasDynamic hasEh hasScript lld : Bool)
    (index : Nat) (name : List Nat) (fed : Unit → Bool) : Option Bool := do
  let marks ← named emitRelocs hasDynamic hasEh
  callback hasScript lld marks index name fed

end DriverPcRetention.Mir
"""


CHECKS = """
open DriverPcRetention.Mir
#guard enters [9,2,0] && !(enters [9,2])
#guard named false false false == some []
#guard named true false false == none
#guard named false true false == none
#guard named false false true == none
#guard callback false false [false,true] 1 [46,98,115,115] (fun _ => false) == some true
#guard kept false false [46,106,99,114] (fun _ => true) == some true
#guard kept false false [46,106,99,114] (fun _ => false) == some false
#guard caller false false false false false 2 [46,98,115,115] (fun _ => true) == some false
"""


def reject(checker, mir, function_name, before, after):
    body = function(mir, function_name)
    check(before in body, f"missing mutation site: {before}")
    try:
        checker(mir.replace(body, body.replace(before, after)))
    except ValueError:
        return
    raise ValueError(f"missed MIR mutation: {before}")


def controls(segments, emit, assign):
    # A well-formed new language should alter the actual decision. Replace
    # .jcr with .bss in the length-four subtrie, keeping its successor edges.
    body = function(segments, "drop_empty_sections::{closure#3}")
    changed = body
    for i, (src, dst) in enumerate(zip(b".jcr", b".bss")):
        if src != dst:
            changed, n = re.subn(r"(\[" + str(i) + r" of 4\]\) -> \[)" + str(src) + r": ",
                                 r"\g<1>" + str(dst) + ": ", changed)
            check(n == 1, "expected one .jcr byte edge")
    mutant = project(segments.replace(body, changed), emit, assign)
    # Check that the altered projection accepts the now-special fed host,
    # then reject the original assertion against that very projection.
    test = CHECKS.splitlines()[-1]
    prefix = mutant + "open DriverPcRetention.Mir\n"
    lean(prefix + test.removesuffix("false") + "true\n")
    rejected = lean(prefix + test + "\n", reject=True)
    check("did not evaluate to `true`" in rejected and "caller" in rejected, rejected)
    reject(project_plan, emit, "plan_sections_with_pool", "copy (_2.0: bool)", "copy (_2.1: bool)")
    reject(project_callback, segments, "drop_empty_sections::{closure#4}", ", const false)", ", const true)")
    reject(project_kept, segments, "drop_empty_sections::{closure#3}", "((*_1).3: &bool)", "((*_1).7: &bool)")
    reject(project_kept, segments, "drop_empty_sections::{closure#3}::{closure#0}", ".0: std::vec::Vec<bool>",
           ".1: std::vec::Vec<bool>")
    reject(project_kept, segments, "drop_empty_sections::{closure#0}", "Ne(", "Eq(")
    guard = unique((re.search(r"\[0: bb(\d+), otherwise: bb(\d+)\]", t)
                    for t in blocks(body).values() if "((*_1).3: &bool)" in t and "switchInt(" in t),
                   "keep_inputs branch")
    reject(project_kept, segments, "drop_empty_sections::{closure#3}", guard[0],
           f"[0: bb{guard[2]}, otherwise: bb{guard[1]}]")
    assignment_controls(assign)


def lean(source, reject=False):
    run = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=source, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(run.returncode == int(reject), run.stdout)
    return run.stdout


CRATES = {"segments": "segments", "emit": "emit-relocs", "assign": "assign-sections"}
NAME = "DriverPcRetentionMir"
EXTRACTED = ROOT / "verification" / "aeneas" / (NAME + ".lean")


def generate(directory, checked):
    declarations()
    inputs = [(directory / (key + ".mir")).read_text() for key in CRATES]
    text = project(*inputs)
    (directory / (NAME + ".lean")).write_text(text)
    check(text == EXTRACTED.read_text(), "stale DriverPcRetentionMir.lean")
    lean(text + CHECKS)
    controls(*inputs)
    print(f"overflow={checked}: plan, guards, kept, drop callback and rejection controls passed", flush=True)


def verify(base):
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True)
    check("commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a" in version, "expected pinned rustc")
    check(struct.calcsize("P") == 8 and not os.getenv("CARGO_BUILD_TARGET"), "native 64-bit target required")
    os.environ.pop("BALD_MIR_DIR", None)
    for checked in (True, False):
        mode = str(checked).lower()
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        directory = base / mode
        directory.mkdir()
        for key, crate in CRATES.items():
            emit_mir("bald-layout-" + crate, directory / (key + ".mir"))
        generate(directory, checked)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", NAME + ".olean", NAME + ".lean"],
                       cwd=directory, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="new directory outside the checkout for both dev modes")
    args = parser.parse_args()
    if args.keep:
        out = args.keep.resolve()
        check(not out.is_relative_to(ROOT), "keep output outside the checkout")
        out.mkdir(parents=True)
        verify(out)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp))
