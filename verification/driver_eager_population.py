"""Check the fresh prepare_loaded call after selection, in both dev MIR modes.

Run python3 verification/driver_eager_population.py from the pinned checkout.
Only the normal path through the named guards is projected. A missed guard,
external failure or unsupported arm gives none, not a Rust error claim.
Like the check of settle_extract, this trusts rustc, the projection, standard
containers, Try, moves, normal drops, no unwinding and successful allocation.
The Rayon zip is interpreted pointwise for disjoint slots. We only prove its
success when every action succeeds without writing. The projection restricts
the zip to equal lengths. No scheduler claim. Only the 64-bit dev target
is supported. Configuration and the original slice at the selector cut
are inputs, including the closure environment. Timer::exclude runs its
closure once. Calls fix the other arguments and abstract helper results.
No proof here of prefix reachability, choice of the loaded wrapper, or
the implementations of selection, reporting and materialization.
It compiles DriverEagerPopulation and DriverEagerPopulation{Types,Controls,Intake},
then DriverOrderedLoad and DriverOrderedLoadControls.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import struct

from driver_eager_population_record import record, controls as record_controls
from proof_mir import ROOT, check, emit_mir


def function(mir, name):
    matches = re.findall(r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.M | re.S)
    check(len(matches) == 1, f"expected one {name}")
    return matches[0]


def blocks(body):
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)
    result = {n: " ".join(code.split()) for n, code in pairs}
    check(len(result) == len(pairs), "duplicate block")
    return result


def closure(mir, n):
    return function(mir, "prepare_population::{closure#" + str(n) + "}")


def location(body):
    return re.search(r"\{closure@[^}]+\}", body.splitlines()[0])[0]


class PathCheck:
    """Match a whole basic block and follow the specified MIR successor.

    @name unifies a local throughout the path (injectively). ~ abstracts
    type spelling, never a local, assignment or additional statement.
    A branch emits the predicate for taking the selected edge.
    """
    def __init__(self, body, start="0", locals_=None):
        self.code = blocks(body)
        self.pc = start
        self.locals = locals_ or {}
        self.lines = []

    def emit(self, line):
        self.lines.append("  " + line)

    def read(self, pattern):
        text = self.code.get(self.pc, "")
        rx = ""
        new = set()
        for part in re.split(r"((?<!\w)@\w+|~|BB|NUM)", pattern):
            if part.startswith("@"):
                key = part[1:]
                if key in self.locals:
                    rx += re.escape(self.locals[key])
                elif key in new:
                    rx += f"(?P={key})"
                else:
                    rx += rf"(?P<{key}>_\d+)"
                    new.add(key)
            elif part == "~":
                rx += r"(?:(?!\b_\d+\b)[^;=])*?"
            elif part == "BB":
                rx += r"bb(\d+)"
            elif part == "NUM":
                rx += r"(\d+)"
            else:
                rx += re.escape(part)
        found = re.fullmatch(rx, text)
        check(found, f"bb{self.pc} expected {pattern}\nfound {text}")
        self.locals.update(found.groupdict())
        check(len(set(self.locals.values())) == len(self.locals), f"aliased locals in bb{self.pc}")
        return [s for i, s in enumerate(found.groups(), 1) if i not in found.re.groupindex.values()]

    def call(self, pattern):
        *args, self.pc = self.read(pattern + " -> [return: BB, unwind~];")
        return args

    def go(self, pattern=""):
        *args, self.pc = self.read((pattern + "; " if pattern else "") + "goto -> BB;")
        return args

    def branch(self, pattern, take, expr=None, cases="0: BB, otherwise: BB"):
        choices = self.read(pattern + " -> [" + cases + "];")
        check(len(set(choices)) == len(choices), "collapsed branch")
        labels = [i.split(":")[0] for i in cases.split(", ")]
        self.pc = choices[labels.index(take)]
        if expr is not None:
            self.emit(f"guard ({expr})" if take != "0" else f"guard (!({expr}))")

    def success(self, result, flow, disc, ty):
        self.call(f"@{flow} = <Result<{ty}, anyhow::Error> as Try>::branch(move @{result})")
        self.branch(f"@{disc} = discriminant(@{flow}); switchInt(move @{disc})", "0",
                    cases="0: BB, 1: BB, otherwise: BB")


def handoff(mir):
    common = "par storage cache output_transaction options timer "
    tail = " lto excluded_lto_symbols layout_prepopulate"
    for func, params in [("prepare_loaded", "loaded"), ("prepare_population", "population select_live materialize")]:
        header = function(mir, func).splitlines()
        for i, name in enumerate((common + params + tail).split(), 1):
            check(header[i].strip() == f"debug {name} => _{i};", f"changed argument {name}")
    p = PathCheck(function(mir, "prepare_loaded"))
    p.call("_0 = prepare_population::<'_, LoadedFile<'_>, ~{select_live_pipelined_globs}, ~{materialize_pre_indexed}>"
           "(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6, copy _7, select_live_pipelined_globs, "
           "materialize_pre_indexed, copy _8, copy _9, copy _10)")
    p.read("return;")


def reorder(mir):
    p = PathCheck(closure(mir, 25), locals_={"self": "_1", "pair": "_2", "out": "_0"})
    p.call("@pos = copy (_2.0: usize); @file = move ((_2.1: ~).0: ~); @ref = no_retag copy ((_2.1: ~).1: &usize); "
           "@input = copy (*@ref); @xs = no_retag copy ((*_1).0: ~); "
           "@at = <Vec<u32> as Index<usize>>::index(copy @xs, copy @input)")
    p.emit("let rank ← extracted[input]?")
    zero, low, high = p.read("@rank = copy (*@at); @ne = Ne(move @rank, const NUM_u32); "
                             "switchInt(move @ne) -> [0: BB, otherwise: BB];")
    check(low != high, "collapsed rank guard")
    p.pc = low
    p.emit(f"guard (rank == {zero})")
    p.call("@load = no_retag copy ((*_1).1: ~); @some = Option::<Vec<u32>>::is_some(copy @load)")
    p.branch("switchInt(move @some)", "0", "loadOrder.isSome")
    p.go("_0 = Result::<(), anyhow::Error>::Ok(const ())")
    p.read("return;")
    p.emit("pure file")
    return "\n".join(p.lines)


def chronology(mir):
    p = PathCheck(closure(mir, 24))
    off, on = p.read("@ref = no_retag copy (_1.0: &bool); @fresh = copy (*@ref); "
                     "switchInt(move @fresh) -> [0: BB, otherwise: BB];")
    p.pc = off
    p.go("_0 = const false")
    end = p.pc
    p.read("return;")
    p.pc = on
    p.call("@prov = no_retag copy (*_2); _0 = Provenance::<'_>::has_read_order(copy @prov)")
    check(p.pc == end, "chronology return")
    return "fresh && hasReadOrder"


OPTION = "1: BB, 0: BB, otherwise: BB"
NEXT = "0: BB, 1: BB, otherwise: BB"
ROOTS = "((_5.5: ~Roots<'_>).8: bool)"
COUNTS = "Vec<(~String, usize, usize)>"


def caller(mir, checked):
    body = function(mir, "prepare_population")
    names = ("units pre gc_pipeline merge_pipeline closure retained why_records replayed "
             "root_options undefined roots globs select").split()
    slots = {name: re.search(rf"debug {name} => (_\d+);", body)[1] for name in names}
    slots.update({f"arg{i}": f"_{i}" for i in range(13)})
    p = PathCheck(body, locals_=slots)
    # Track rustc's drop flags independently of data locals. In particular
    # order has been moved when the return sequence tests its flag.
    first = 698 if checked else 691
    flags = {}
    read = p.read

    def data(pattern):
        def flag(m):
            if int(m[1]) < first:
                return m[0]
            flags[int(m[1])] = m[2]
            return ""
        p.code[p.pc] = re.sub(r"_(\d+) = const (true|false); ", flag, p.code[p.pc])
        values = read(pattern)
        check(all(int(x[1:]) < first for x in p.locals.values()), "used drop flag as data")
        return values

    p.read = data
    p.call("@slice = &_7; @units = Vec::<U>::as_slice(move @slice)")
    flags.clear()
    # The cut assumes the original population slice and the prefix state
    # at construction of select. Check which closure and arguments reach
    # the ordinary call without replay or a parallel GC join.
    selector = location(closure(mir, 3))
    p.pc, = [n for n, line in p.code.items() if f"= {selector} {{" in line]
    fields = ("excluded_libraries expressions undefined definitions forced wrap lto ld_lld record_load_order "
              "keep_commons skip_backward skip_backward_from_dsos").split()
    borrow = "".join(f"@root{i} = &(@root_options.{i}: ~); " for i in range(12) if i != 2)
    captures = "".join(f"root_options__{k}: move @root{i}, " for i, k in enumerate(fields) if i != 2)
    p.branch("@rootsRef = &@roots; " + borrow + "@mergeRef = &@merge_pipeline; @gcRef = &@gc_pipeline; "
             "@an = &@analyze; @slot = &mut @whySlot; @gl = &@globs; @storage = &_2; @pr = &@pre; @fn = &_8; "
             "@select = " + selector + " { roots: move @rootsRef, " + captures +
             "merge_pipeline: move @mergeRef, gc_pipeline: move @gcRef, analyze: move @an, why: move @slot, "
             "globs: move @gl, storage: move @storage, units: copy @units, pre: move @pr, select_live: move @fn }; "
             "@old = discriminant(@retained); switchInt(move @old)", "0", "c.retained", OPTION)
    p.call("@pipe = &@gc_pipeline; @join = Option::<GcPipeline<'_>>::as_ref(move @pipe)")
    p.branch("@joinDisc = discriminant(@join); switchInt(move @joinDisc)", "0", "c.gcPipeline", OPTION)
    p.call("@sel = &mut @select; @args = (copy _1,); @result = <" + selector +
           " as FnMut<(&Par,)>>::call_mut(move @sel, move @args)")
    p.success("result", "flow", "disc", "~Selection")
    p.go("@value = move ((@flow as Continue).0: ~Selection); @selection = move @value")
    p.emit("let s ← c.select population")
    p.branch("@gc = copy ((_5.4: ~PipelineOptions).3: bool); switchInt(move @gc)", "0", "c.gcBackrefs")
    p.branch("@finish = discriminant(@closure); switchInt(move @finish)", "0", "c.closure", OPTION)
    p.branch("@live = move (@selection.3: ~); @order = move (@selection.4: ~); "
             "@load = move (@selection.5: ~); @at = move (@selection.6: ~); "
             "@script = move (@selection.0: ~); @provided = move (@selection.1: ~); "
             "@name = ~ { units: copy @units }; @back = discriminant(((_5.6: ~).10: ~)); "
             "switchInt(move @back)", "0", "c.backrefs", OPTION)
    reports(p, mir, checked)
    p.call("@ord = &@order; @empty = Vec::<usize>::is_empty(move @ord)")
    p.call("@fresh = Not(move @empty); @ranks = Vec::<u32>::new()")
    p.emit("let fresh := !s.order.isEmpty")
    p.branch(f"@count = const 0_u32; @lld = copy {ROOTS}; switchInt(move @lld)", "0", "c.lld")
    p.emit("let retained : Nat := 0")
    p.call("@plugins = &_10; @lto = Option::<~>::is_some(move @plugins)")
    p.branch("switchInt(move @lto)", "0", "c.lto")
    p.call("@r = copy @count; @a = <u64 as From<u32>>::from(move @r)")
    p.call("@ord2 = &@order; @n = Vec::<usize>::len(move @ord2)")
    prefix = "@b = move @n as u64 (IntToInt); "
    if checked:
        p.pc, = p.read(prefix + "@sum = AddWithOverflow(copy @a, copy @b); assert(!move (@sum.1: bool), "
                       '"~", move @a, move @b) -> [success: BB, unwind~];')
        prefix = "@total = move (@sum.0: u64); "
        p.emit("guard (retained + s.order.length < 2^64)")
        total = "retained + s.order.length"
    else:
        prefix += "@total = Add(move @a, move @b); "
        total = "(retained + s.order.length) % 2^64"
    bound, = p.call(prefix + "@small = Lt(move @total, const NUM_u64); @fail = anyhow::__private::not::<bool>(move @small)")
    p.branch("switchInt(move @fail)", "0", f"!decide ({total} < {bound})")
    for i in (1, 2):
        p.branch(f"@r{i} = copy @count; @ne{i} = Ne(move @r{i}, const 0_u32); switchInt(move @ne{i})",
                 "0", "retained != 0")
    p.go("@rerank = const false")
    p.call("@loaded = Vec::<usize>::new()")
    p.emit("let loadedAt : List Nat := []")
    p.branch("@test = copy @rerank; switchInt(move @test)", "0", "false")
    p.branch(f"@ld = copy {ROOTS}; switchInt(move @ld)", "0", "c.lld")
    p.call("@times = &@at; @none = Vec::<(usize, usize)>::is_empty(move @times)")
    p.branch("switchInt(move @none)", "otherwise", "s.loadAt.isEmpty")
    p.call("@ord3 = &@order; @deref = <Vec<usize> as Deref>::deref(move @ord3)")
    p.call("@sorted = core::slice::<impl [usize]>::is_sorted(copy @deref)")
    p.branch("switchInt(move @sorted)", "otherwise", "decide (s.order.Pairwise (· ≤ ·))")
    p.branch("@replay = copy @replayed; switchInt(move @replay)", "0", "c.replayed")
    p.call("@lazy = Vec::<bool>::new()")
    p.emit("let lazyMask : List Bool := []")
    p.go()
    materialize(p, mir)
    finish(p, first, flags)
    return "\n".join(p.lines)


def reports(p, mir, checked):
    p.call("@prov = &mut (_5.1: ~); @opt = Option::<~>::as_mut(move @prov)")
    p.call("@l = &@live; @why = &@why_records; @f = &@name; @merge = ~ { live: move @l, "
           "why_records: move @why, name_of: move @f }; @merged = Option::<~>::and_then::<~>(move @opt, move @merge)")
    p.emit("guard c.provenance.isNone")
    for i, (src, ty) in enumerate([("live", "bool"), ("why_records", "~WhyExtract<'_>")]):
        p.call(f"@hist{i} = &@merged; @h{i} = Option::<~>::as_ref(move @hist{i})")
        p.call(f"@v{i} = &@{src}; @sl{i} = Vec::<{ty}>::as_slice(move @v{i})")
        p.call(f"@report{i} = Option::<~>::map_or::<&[{ty}], ~>(move @h{i}, move @sl{i}, const ZeroSized: ~)")
    p.branch("@history = &@merged; @namer = &@name; @reportName = ~ { merged: move @history, name_of: move @namer }; "
             "@map = copy ((_5.6: ~).4: bool); switchInt(move @map)", "0", "c.mapEnabled")
    p.go("@render = const false")
    p.call("@ref = &@reportName; @writer = ~ { report_why: copy @report1, report_name: move @ref }; "
           "@members = core::bool::<impl bool>::then::<Vec<u8>, ~>(move @render, move @writer)")
    p.emit("let archiveMembers : Option (List Nat) := none")
    names = ("why_extract archive_stats archive_occurrences count_symbols map trace trace_inputs "
             "lld entry undefined_glob backrefs").split()
    captures = "".join(f"@rep{i} = &((_5.6: ~).{i}: ~); " for i in range(11))
    fields = "".join(f"options__reports__{field}: move @rep{i}, " for i, field in enumerate(names))
    report = closure(mir, 13)
    p.call(captures + "@u = &@undefined; @rn = &@reportName; @job = " + location(report) + " { par: copy _1, " +
           fields + "undefined: move @u, output_transaction: copy _4, report_live: copy @report0, "
           "report_why: copy @report1, report_name: move @rn }; @rc = Timer::exclude::<Result<~, anyhow::Error>, ~>"
           "(copy _6, move @job)")
    q = PathCheck(report)
    q.call("_7 = no_retag copy (_1.0: &bald_par::Par); _8 = no_retag copy (_1.9: ~); _4 = copy (*_8); "
           "_9 = no_retag copy (_1.1: ~); _10 = no_retag copy (_1.12: ~); _5 = ~ { options__reports__why_extract: "
           "copy _9, undefined: copy _10 }; _3 = Option::<&[u8]>::filter::<~>(move _4, move _5)")
    refs = "".join(f"_{11+i} = no_retag copy (_1.{j}: ~); " for i, j in enumerate([*range(1, 9), 10, 11]))
    args = ", ".join(name + (": move _3" if i == 8 else f": copy (*_{11+i-(i>8)})") for i, name in enumerate(names))
    q.call(refs + "_2 = ~ExtractionReports::<'_> { " + args + " }; _21 = no_retag copy (_1.13: ~); "
           "_22 = no_retag copy (_1.14: &[bool]); _23 = no_retag copy (_1.15: ~); _24 = no_retag copy (_1.16: ~); "
           "_6 = copy _24 as &dyn std::ops::Fn(~) -> ~ (PointerCoercion(Unsize, Implicit)); "
           "_0 = write_extraction_reports(copy _7, move _2, copy _21, copy _22, copy _23, move _6)")
    q.read("return;")
    p.success("rc", "rf", "rd", COUNTS)
    p.call('@counts = move ((@rf as Continue).0: ~); @archiveCounts = move @counts; @label = const "extract"; '
           '@phase = Timer::phase(copy _6, move @label)')
    p.emit("let counts ← c.writeExtractionReports s.live s.whyRecords")
    trace(p, checked)


def trace(p, checked):
    p.call("@range = copy (_5.3: ~); @len = PtrMetadata(copy @units); @all = (const 0_usize, move @len); "
           "@limits = Option::<(usize, usize)>::unwrap_or(move @range, move @all)")
    p.emit("let (start, size) := c.traceInputs.getD (0, population.length)")
    p.call("@start = copy (@limits.0: usize); @size = copy (@limits.1: usize); @names = no_retag copy (_5.2: ~); "
           "@undef = no_retag copy ((_5.5: ~).2: ~); @it = core::slice::<impl [Name]>::iter(copy @undef)")
    p.call("@bytes = <~ as Iterator>::map::<&[u8], ~>(move @it, const ZeroSized: ~)")
    p.call(f"@mode = copy {ROOTS}; @cmd = command_line::<'_, ~>(copy @names, move @bytes, move @mode)")
    p.call('@ctx = <Result<(), ~> as anyhow::Context<(), ~>>::context::<&str>(move @cmd, '
           'const "cannot write --trace-symbol report")')
    p.success("ctx", "cf", "cd", "()")
    p.emit("guard c.commandLineOK")
    for i, (ty, operand, length) in enumerate([("[U]", "copy @units", "population"), ("Vec<bool>", "move @lv", "s.live")]):
        prefix = "" if i == 0 else "@lv = &@live; "
        if checked:
            p.pc, = p.read(prefix + f'@add{i} = AddWithOverflow(copy @start, copy @size); assert(!move (@add{i}.1: bool), '
                           '"~", copy @start, copy @size) -> [success: BB, unwind~];')
            prefix = f"@end{i} = move (@add{i}.0: usize); "
            p.emit("guard (start + size < 2^64)")
            end = "start + size"
        else:
            prefix += f"@end{i} = Add(copy @start, copy @size); "
            end = "(start + size) % 2^64"
        p.call(prefix + f"@rng{i} = std::ops::Range::<usize> {{ start: copy @start, end: move @end{i} }}; "
               f"@slice{i} = <{ty} as Index<std::ops::Range<usize>>>::index({operand}, move @rng{i})")
        p.emit(f"guard (start ≤ {end} ∧ {end} ≤ {length}.length)")
    p.call("@symbols = no_retag copy (_5.2: ~); @root = &@roots; @undefineds = <Vec<Name> as Deref>::deref(copy @root)")
    fields = ("excluded_libraries expressions undefined definitions forced wrap lto ld_lld record_load_order "
              "keep_commons skip_backward skip_backward_from_dsos").split()
    args = ", ".join(f"{name}: copy " + ("@undefineds" if i == 2 else f"(@root_options.{i}: ~)")
                     for i, name in enumerate(fields))
    p.call("@build = bald_resolve_extract_types::Roots::<'_> { " + args + " }; @settings = &@build; "
           "@nil = Option::<&[bool]>::None; @reported = bald_elf_symbol_trace::report::<'_, U>"
           "(copy _1, copy @slice0, copy @slice1, copy @symbols, copy @settings, move @nil)")
    p.emit(f"guard (c.traceReturns ((population.drop start).take ({end} - start)) ((s.live.drop start).take ({end} - start)))")


def materialize(p, mir):
    p.call("@mat = move _9; @pop = move _7; @bits = &@live; @mask = <Vec<bool> as Deref>::deref(copy @bits)")
    p.call("@parse = &@pre; @parsed = Option::<PreParsed<'_>>::as_ref(move @parse)")
    p.call("@tuple = (copy _1, copy _2, move @pop, copy @mask, move @parsed); "
           "@resultM = <impl FnOnce(~) -> ~ as FnOnce<(&Par, &LinkStorage, Vec<U>, &[bool], Option<&PreParsed<'_>>)>>"
           "::call_once(move @mat, move @tuple)")
    p.success("resultM", "mf", "md", "MaterializedInputs<'_>")
    p.emit("let m ← c.materializePreIndexed population s.live c.pre")
    p.call("@m = move ((@mf as Continue).0: ~MaterializedInputs<'_>); @files = copy (@m.0: ~); "
           "@dsos = copy (@m.1: ~); @indices = copy (@m.2: ~); @dsoIndices = copy (@m.3: ~); "
           "@maskRef = &@lazy; @skip = Vec::<bool>::is_empty(move @maskRef)")
    p.branch("switchInt(move @skip)", "otherwise", "lazyMask.isEmpty")
    p.call("@mut = &mut @files; @sliceMut = <Vec<&ObjectFile<'_>> as DerefMut>::deref_mut(copy @mut)")
    p.call("@patched = record_members(copy _1, copy _2, copy _3, copy @sliceMut)")
    p.emit("let files ← recordMembers c.cacheEnabled m.files")
    p.branch("@r3 = copy @count; @zero = Eq(move @r3, const 0_u32); switchInt(move @zero)", "otherwise", "retained == 0")
    p.call("@dest = &mut @ranks; @bitsRef = &@live; @length = Vec::<bool>::len(move @bitsRef)")
    initial, = p.call("@resize = Vec::<u32>::resize(move @dest, move @length, const NUM_u32)")
    p.emit(f"let extracted := List.replicate s.live.length ({initial} : Nat)")
    p.call("@ord4 = move @order; @iter = <Vec<usize> as IntoIterator>::into_iter(move @ord4)")
    p.call("@enum = <~ as Iterator>::enumerate(move @iter)")
    p.call("@into = <~ as IntoIterator>::into_iter(move @enum)")
    p.go("@loop = move @into")
    p.call("@cursor = &mut @loop; @next = <~ as Iterator>::next(copy @cursor)")
    p.branch("@d = discriminant(@next); switchInt(move @d)", "0", "!s.order.isEmpty", NEXT)
    p.call("drop(@loop)")
    p.call("@time = move @at; @into2 = <Vec<(usize, usize)> as IntoIterator>::into_iter(move @time)")
    p.go("@loop2 = move @into2")
    p.call("@cursor2 = &mut @loop2; @next2 = <~ as Iterator>::next(copy @cursor2)")
    p.branch("@d2 = discriminant(@next2); switchInt(move @d2)", "0", "!s.loadAt.isEmpty", NEXT)
    p.call("drop(@loop2)")
    p.call("@a1 = &@loaded; @a2 = &@ranks; @key = ~ { loaded_at: move @a1, extracted: move @a2 }; "
           "@a3 = &@loaded; @noSort = Vec::<usize>::is_empty(move @a3)")
    p.branch("switchInt(move @noSort)", "otherwise", "loadedAt.isEmpty")
    p.call("@source = &(_5.1: ~); @provRef = Option::<~>::as_deref(move @source)")
    pred = location(closure(mir, 24))
    p.call(f"@fref = &@fresh; @filter = {pred} {{ fresh: move @fref }}; "
           f"@chrono = Option::<&Provenance<'_>>::filter::<{pred}>(move @provRef, move @filter)")
    p.emit(f"let chronology := c.provenance.filter fun hasReadOrder => {chronology(mir)}")
    p.branch("@r4 = copy @count; @past = Ne(move @r4, const 0_u32); switchInt(move @past)", "0", "retained != 0")
    p.call("@cr = &@chrono; @some = Option::<&Provenance<'_>>::is_some(move @cr)")
    p.branch("switchInt(move @some)", "0", "chronology.isSome")
    step = location(closure(mir, 25))
    p.call(f"@xs = &@ranks; @ys = &@load; @ldRef = &{ROOTS}; @action = {step} "
           "{ extracted: move @xs, load_order: move @ys, options__roots__ld_lld: move @ldRef, storage: copy _2 }; "
           "@objects = &mut @files; @par = Par::iter_mut::<'_, Vec<&ObjectFile<'_>>>(copy _1, copy @objects)")
    p.call("@ids = &@indices; @zip = <~ as rayon::iter::IndexedParallelIterator>::zip::<&Vec<usize>>(move @par, move @ids)")
    p.call("@numbered = <~ as rayon::iter::IndexedParallelIterator>::enumerate(move @zip)")
    p.call("@grain = <~ as rayon::iter::IndexedParallelIterator>::with_min_len(move @numbered, const 64_usize)")
    p.call(f"@each = <~ as rayon::iter::ParallelIterator>::try_for_each::<{step}, Result<(), anyhow::Error>>"
           "(move @grain, copy @action)")
    p.success("each", "ef", "ed", "()")
    p.emit("guard (files.length == m.fileIndices.length)")
    p.emit("let final ← (files.zip m.fileIndices).mapM fun (file, i) => reorder extracted s.loadOrder file i")


def finish(p, first, flags):
    p.call("@patterns = &@globs; @glob = Option::<(&[String], usize)>::is_some(move @patterns)")
    p.branch("switchInt(move @glob)", "0", "c.globs")
    p.go("@namesOut = move @undefined")
    p.call("@extend = &mut @namesOut; @scr = move @script; @sc = <Option<Vec<Name>> as IntoIterator>::into_iter(move @scr)")
    p.call("@flat = <~ as Iterator>::flatten(move @sc)")
    p.call("@added = <Vec<Name> as Extend<Name>>::extend::<~>(move @extend, move @flat)")
    p.emit("let undefined := c.undefined ++ s.scriptUndefined.getD []")
    p.call("@cross = copy ((_5.5: ~).9: bool); @ix = &@indices; @la = &@loaded; "
           "@collect = ~ { file_indices: move @ix, loaded_at: move @la }; "
           "@xref = core::bool::<impl bool>::then::<Vec<usize>, ~>(move @cross, move @collect)")
    p.emit("guard (!c.crossRef)")
    p.branch(f"@lldOut = copy {ROOTS}; switchInt(move @lldOut)", "0", "c.lld")
    p.call("@memberNames = Vec::<(usize, &ObjectFile<'_>)>::new()")
    p.go()
    p.call("@insert = <~Insertions<'_> as Default>::default()")
    p.call("@ltoNames = Vec::<Name>::new()")
    p.call("@ir = Option::<~>::None; @defs = Vec::<&[u8]>::new()")
    p.call("@lazyDefs = Vec::<&[u8]>::new()")
    p.call("@versions = Vec::<&[u8]>::new()")
    p.call("@scriptOut = move @provided; @early = Option::<~>::None; @archive = move @members; "
           "@unclaimed = Option::<~>::None; @workers = Option::<usize>::None; "
           "@promoted = const prepare_population::<~>::promoted[0]; @debug = copy @promoted as ~ "
           "(PointerCoercion(Unsize, Implicit)); @undefOut = move @namesOut; @countsOut = move @archiveCounts; "
           "@excluded = move _11; @fo = move @files; @io = move @indices; @do = move @dsos; @dio = move @dsoIndices; "
           "@lo = move @load; @xo = move @xref; @needed = <~NeededLibraries<'_> as Default>::default()")
    p.call("@mo = move @merge_pipeline; @go = move @gc_pipeline; @pluginsOut = move _10; @layout = move _12; "
           "@target = copy (_5.0: ~); @prepared = PreparedLink::<'_> { lld_symbol_names: move @insert, "
           "lld_member_names: move @memberNames, lto_undefined: move @ltoNames, lto_ir: move @ir, "
           "lto_definitions: move @defs, lazy_definitions: move @lazyDefs, lazy_default_versions: move @versions, "
           "script_provided: move @scriptOut, early_defined: move @early, undefined: move @undefOut, "
           "archive_counts: move @countsOut, archive_members: move @archive, unclaimed_ir: move @unclaimed, "
           "files: move @fo, debug_inputs: move @debug, file_indices: move @io, dsos: move @do, dso_indices: move @dio, "
           "load_order: move @lo, cross_ref_indices: move @xo, needed: move @needed, merge_pipeline: move @mo, "
           "gc_pipeline: move @go, lto: move @pluginsOut, excluded_lto_symbols: move @excluded, "
           "layout_prepopulate: move @layout, write_workers: move @workers, lazy_target: move @target }; "
           "_0 = Result::<PreparedLink<'_>, anyhow::Error>::Ok(move @prepared); drop(@lazy)")
    for name in ["@loaded", "@ranks", "@merged"]:
        p.call(f"drop({name})")
    p.branch(f"switchInt(copy _{first})", "0")
    check(flags[first] == "false", "order dropped twice")
    for name in ["@live", "(@selection.2: ~)", "@roots", "@why_records", "@rest", "@pre", "_8", "_5"]:
        p.call(f"drop({name})")
    p.read("return;")
    p.emit("pure ⟨final, m.fileIndices, m.dsos, m.dsoIndices, s.loadOrder, [], none,")
    p.emit("  undefined, s.scriptProvided, counts, archiveMembers⟩")


def project(mir, patch, checked):
    handoff(mir)
    return f"""import DriverEagerPopulationTypes

{record(patch)}
namespace DriverEagerPopulation

def reorder {{α : Type}} (extracted : List Nat) (loadOrder : Option (List Nat))
    (file : α) (input : Nat) : Option α := do
{reorder(mir)}

def prepareLoaded {{α : Type}} (c : Calls α) (population : List α) : Option (Prepared α) := do
{caller(mir, checked)}

end DriverEagerPopulation
"""


def mutations(mir, patch, checked):
    """Alter the actual MIR, including same-typed operands and CFG edges."""
    record_controls(patch)
    body = function(mir, "prepare_population")
    index, = re.findall(r"file_indices: move (_\d+), dsos:", body)
    other, = re.findall(r"dso_indices: move (_\d+), load_order:", body)
    inputs, = re.findall(r"(_\d+) = move _7;", body)
    live, = re.findall(r"debug live => (_\d+);", body)
    lazy, = re.findall(r"debug lazy => (_\d+);", body)
    ids, = re.findall(r"debug file_indices => (_\d+);", body)
    dsos, = re.findall(r"debug dso_indices => (_\d+);", body)
    zipped, = re.findall(rf"(_\d+ = &{ids};\s+_\d+ = <rayon::slice::IterMut)", body)
    resize = re.findall(r"Vec::<u32>::resize\(move _\d+, move _\d+, const 0_u32\)", body)[-1]
    success, = re.findall(r"as Try>::branch\(move _\d+\) -> \[return: bb(\d+)", body[body.index(inputs + " = move _7;"):
                          body.index(" = record_members(")])
    branch = re.search(r"0: bb(\d+), 1: bb(\d+)", blocks(body)[success])
    rank = closure(mir, 25)
    pred = closure(mir, 24)
    report = closure(mir, 13)
    for part, old, new in [
        (function(mir, "prepare_loaded"), ", materialize_pre_indexed, copy", ", select_live_pipelined_globs, copy"),
        (body, inputs + " = move _7;", inputs + " = move _8;"),
        (body, f"move {inputs}, copy ", f"move {inputs}, move "),
        (body, f"file_indices: move {index}, dsos:", f"file_indices: move {other}, dsos:"),
        (body, branch[0], f"0: bb{branch[2]}, 1: bb{branch[1]}"),
        (body, " = core::slice::<impl [usize]>::is_sorted(", " = core::slice::<impl [usize]>::is_empty("),
        (body, zipped, zipped.replace("&" + ids, "&" + dsos)),
        (body, " = record_members(", " = record_enabled_members("),
        (body, " = Par::iter_mut::", " = Par::iter::"),
        (body, f" = &{live};\n        " + ("_492" if checked else "_486"),
         f" = &{lazy};\n        " + ("_492" if checked else "_486")),
        (rank, "copy (*_8)", "copy _3"),
        (pred, "_0 = const false;", "_0 = const true;"),
        (report, "copy _22, copy _23", "copy _23, copy _22"),
    ]:
        check(part.count(old) == 1, f"stale control {old}")
        try:
            project(mir.replace(part, part.replace(old, new)), patch, checked)
        except ValueError:
            continue
        raise ValueError(f"accepted mutation {new}")
    # This edit must translate, then break the actual proof.
    check(body.count(resize) == 1, "stale resize")
    changed = body.replace(resize, resize.replace("0_u32", "1_u32"))
    return project(mir.replace(body, changed), patch, checked)


MODULE = "DriverEagerPopulation"
AUDITS = {
    MODULE: "recordMembers_disabled recordMembers_enabled noWrite unchanged transfer prepared loaded",
    MODULE + "Controls": "inhabited occurrences rejectReports rejectOrdering rejectMaterializer",
    MODULE + "Intake": "eagerLoaded eagerPair eagerIntake",
    "DriverOrderedLoad": "pair ordered execution",
    "DriverOrderedLoadControls": "repeated shared",
}


def compile_lean(directory, refs, name, negative=False):
    source = name + ".lean"
    if name != MODULE + "Mir":
        (directory / source).write_bytes((ROOT / "verification" / source).read_bytes())
    result = subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", source],
                            cwd=directory, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [directory, refs]))),
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout
    (directory / (name + ".log")).write_text(output)
    if negative:
        check(result.returncode != 0 and "unsolved goals" in output and "replicate population.length 1" in output,
              "nonzero extraction must fail the proof:\n" + output)
        return
    print(output, end="")
    result.check_returncode()
    for theorem in AUDITS.get(name, "").split():
        found = re.search(r"'[\w.]+\." + theorem +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", output)
        check(found, "missing audit " + theorem)
        if found[1]:
            check({x.strip() for x in found[1].split(",")} <= {"propext", "Classical.choice", "Quot.sound"},
                  "unexpected axioms " + theorem)


def verify(base):
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    rust = subprocess.check_output(["rustc", "--version"], cwd=ROOT, text=True).strip()
    pin = re.search(r'channel = "(.*?)"', (ROOT / "rust-toolchain.toml").read_text())[1]
    check(rust.split()[1] == pin, rust)
    check(struct.calcsize("P") == 8 and not os.getenv("CARGO_BUILD_TARGET"), "use the native 64-bit host")
    print(rust, flush=True)
    refs = base / "refs"
    refs.mkdir()
    subprocess.run(["python3", "../scripts/compile-lean.py", "--deps", "DriverProductionObserveInput",
                    "DriverCallerSelection", "DriverScopeJoinRoute"],
                   cwd=ROOT / "verification", env=dict(os.environ, LEAN_PATH=str(refs)), check=True)
    os.environ.pop("BALD_MIR_DIR", None)
    for mode in ["true", "false"]:
        directory = base / mode
        directory.mkdir()
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        print(f"dev overflow-checks={mode} debug-assertions={mode}", flush=True)
        paths = []
        for package in ["bald-elf-archive-prepare", "bald-elf-archive-patch"]:
            path = directory / (package + ".mir")
            emit_mir(package, path)
            paths.append(path.read_text())
        args = (*paths, mode == "true")
        source = MODULE + "Mir.lean"
        (directory / source).write_text(project(*args))
        modules = (MODULE + "Types", MODULE + "Mir", *AUDITS)
        for name in modules:
            compile_lean(directory, refs, name)
        bad = directory / "mutation"
        bad.mkdir()
        (bad / source).write_text(mutations(*args))
        compile_lean(bad, directory, MODULE + "Mir")
        compile_lean(bad, directory, MODULE, negative=True)
        audits = sum(len(names.split()) for names in AUDITS.values())
        print(f"{mode}: {len(modules)} modules, {audits} audits, 17 MIR rejections and nonzero rank proof rejection passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="new output directory outside the checkout")
    options = parser.parse_args()
    if options.keep:
        destination = options.keep.resolve()
        check(not destination.is_relative_to(ROOT), "keep verifier output outside Git")
        destination.mkdir()
        verify(destination)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp))
