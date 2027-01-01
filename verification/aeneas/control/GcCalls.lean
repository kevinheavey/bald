import CallPaths
import Control_bald_gc_mark
import Control_bald_gc_pre
import Control_bald_gc_unwind

/-!
The order in which section GC calls its proved parts, and what it hands them. The functions that do this start threads, so they
do not translate. `CallPaths` finds the calls by name.
-/
namespace GcCalls
open CallPaths

open Control_bald_gc_mark Control_bald_gc_pre Control_bald_gc_unwind

/-- The tables that the scan of a file fills. -/
def tables := "Writers{offsets: new#2, edges: new#3, referenced: new#4, collectable: new#5, pinned: new#6, fdes: new#7, personalities: new#8}"
/-- What the rest of `file_pre` makes of them. -/
def made := "FilePre{edges: renumber, referenced: new#4.words, rank: slice_zeroed#5, fdes: copy_slice#1, personalities: copy_slice#3, " ++
  "pinned: copy_slice#2, collectable: new#5.words}"
def finished : List String := ["finish(new#2, new#3)","group_companions(self._1, new#5.words)","renumber(finish?, new#4.words, slice_zeroed#5)",
  s!"call(self._2, \{self._1, {made}, const false})",s!"_0 := Ok\{{made}}"]

/-- The entry point, as both starts of the marking root it: only a section that was not marked goes on the worklist. -/
def entry (files found : String) (last : List String) : List (List String) :=
  let look := s!"sym_real_section({files}[index({found}.section.file)], index({found}.section.sym))"
  let id := s!"new({found}.section.file, sym_real_section?)"
  [last,look :: last,[look,id,"mark_root(prepare_gc.live, new#1)","mark_root = false"] ++ last,
    [look,id,"mark_root(prepare_gc.live, new#1)","mark_root = true",id,"push(prepare_gc.worklist, new#2)"] ++ last]

/-- The two guards for sharing one file's referenced-symbol bitmap. -/
def manyTargets := "(unwrap_or >= (const 1usize << const 16i32))"
def manyWorkers := "(current_num_threads > const 1usize)"
def oneFile := "file_targets(self._4, from_usize_unchecked, index(self._0, args.1.0), self._3, self._5, self._6, with_arena)"

def late := "[exported_section_roots | dynamic_reference_roots]"
def noAlias := [("is_empty(edges)","false")]

/-- The functions in the order in which a link runs them. -/
def items : List Item := [
  -- A file from the cache, one with too many sections, a scan in one piece and one in chunks.
  { called := "file_pre", program := fn_file, params := closure, sets := ["_0"]
    watch := ["check_all_deferred(","call(","scan_sections(","finish(","group_companions(","renumber("]
    words := each [[["call(self._0, {args.0, self._1})"]],
      [["check_all_deferred(self._1)","call(self._2, {self._1, call#1?, const true})","_0 := Ok{call#1?}"],["_0 := Err{msg}"],
       s!"scan_sections(self._1, Range\{start: const 0usize, end: len(self._1.sections)}, {tables})" :: finished,finished]] },
  { called := "scan_chunk", program := fn_chunk, params := closure, watch := ["scan_chunk("]
    words := [["scan_chunk(self._0, Range{start: (args.0 * self._1), end: min})"]] },
  { called := "replay", program := fn_file, params := closure, round := some "next", upto := some "finish", watch := ["next(","replay(","finish("]
    words := [["next(into_iter#3)",s!"replay(next?, {tables})"],["next(into_iter#3)","finish(new#2, new#3)"]] },
  { called := "assemble", program := fn_assemble, params := names ["par","files","per_file"], sets := ["_0","fde_groups"], watch := ["par_collect_ok("]
    words := [["par_collect_ok(par, map#1)","fde_groups := collect",
      "_0 := Ok{GcPre{per_file: with_capacity#1, referenced: with_capacity#2, rank: with_capacity#3, fdes: with_capacity#4, " ++
      "fde_groups: new#1, pinned: new#2, personalities: new#3, collectable: with_capacity#5}}"]] },
  -- Each file adds one row to each table.
  { called := "assemble, a file", program := fn_assemble, params := names ["par","files","per_file"], round := some "next"
    watch := ["next(","push(","extend("]
    words := [["next(into_iter#3)"],["next(into_iter#3)","push(with_capacity#1, next?.1.edges)","push(with_capacity#2, next?.1.referenced)",
      "push(with_capacity#3, next?.1.rank)","push(with_capacity#4, next?.1.fdes)","extend(new#2, map#2)","extend(new#3, map#3)",
      "push(with_capacity#5, next?.1.collectable)"]] },
  -- `policy.0` is LLD mode.
  { called := "prepare_gc", program := fn_prepare, params := names ["par","storage","files","pre","keys","policy","lookups","discarded"]
    sets := ["_0"], tests := ["policy.0"], watch := ["gnu_frame_roots(","mark_roots(","recording(","record_targets("]
    words := each [[["recording(files, policy.3)"]],
      [["policy.0 = false","record_targets(files, pre, collect#1)","gnu_frame_roots(par, pre, files, record_targets)","mark_roots(gnu_frame_roots, new#1, FrameRoots{recording})"],["policy.0 = true"]],
      [["mark_roots(pre.pinned, new#1, Pins{files: files, discarded: discarded, live: recording, lld: policy.0, " ++
          "replacing: policy.1, relocatable: policy.2})",
        "_0 := GcEarly{storage: storage, pre: pre, live: recording, worklist: new#1, targets: collect#1, rings: collect#2, fdes: default, " ++
          "cache: new#2, def_sections: new#3}"]]] },
  { called := "gnu_frame_roots", program := fn_frames, params := names ["par","pre","files","section_of"], sets := ["_0"]
    watch := ["iter(","enumerate(","flat_map_iter(","collect("]
    words := [[],["iter(par, pre.fdes)","enumerate(iter)","flat_map_iter(enumerate, closure{files, section_of})","collect(flat_map_iter)"]] },
  { called := "gnu_frame_roots, a file", program := fn_framesOf, params := closure, watch := ["new(","undefined_functions("]
    words := [["new(args.0.1)","undefined_functions(self._0[args.0.0], new, closure{self._1, from_usize_unchecked})"]] },
  { called := "record_targets", program := fn_leads, params := closure, watch := ["record_target("]
    words := [["record_target(self._0[index(args.0)], args.0, {index(self._1.referenced, index(args.0)), index(self._1.rank, index(args.0))}, " ++
      "self._2[index(args.0)], args.1)"]] },
  { called := "prepare_gc, the targets of a file", program := fn_targets, params := closure, sets := ["_0"]
    tests := [manyTargets,manyWorkers], watch := ["file_targets(","current_num_threads(","chunks(","filter_map(","for_each("]
    words := [[manyTargets ++ " = false",oneFile,"_0 := with_arena"],
      [manyTargets ++ " = true","current_num_threads()",manyWorkers ++ " = false",oneFile,"_0 := with_arena"],
      [manyTargets ++ " = true","current_num_threads()",manyWorkers ++ " = true",
        "chunks(index(self._0, args.1.0), bald_gc_mark::prepare_gc::{closure}::WORDS)",
        "filter_map(enumerate, closure{with_arena})",
        "for_each(into_iter, closure{self._3, args.1.1.symbols, self._4, from_usize_unchecked, self._5, self._6})","_0 := with_arena"]] },
  { called := "prepare_gc, a run of references", program := fn_runTargets, params := closure, watch := ["file_targets("]
    words := [["file_targets(self._2, self._3, args.0.1, RunDefinitions{source: self._0, first: args.0.0, symbols: len(self._1)}, " ++
        "self._4, self._5, args.0.2)"]] },
  { called := "gc_early", program := fn_early, params := names ["par","storage","files","mid","pre","entry","policy","discarded"]
    tests := ["mark_root"], sets := ["_0"], watch := ["prepare_gc(","lookup_def(","sym_real_section(","new(","mark_root(","push("]
    words := each [[["prepare_gc(par, storage, files, pre, len(mid.0.globals), policy, {MidDefinitions{files: files, mid: mid.0}, mid.1}, discarded)",
      "lookup_def(mid.0, entry)"]],entry "files" "lookup_def?" ["_0 := prepare_gc"]] },
  { called := "gc_drain", program := fn_drain, params := names ["par","early","files"], sets := ["fdes"], watch := ["new(","join(","fde_fixpoint("]
    words := [["new(early.pre, early.targets, early.rings, files)",
      "join(par, closure{early.pre, early.targets, files}, closure{new, early.live, early.worklist})","fdes := join.0",
      "fde_fixpoint(par, new, early.live, early.fdes)"]] },
  { called := "gc_drain, the records", program := fn_armBeside, params := closure, watch := ["arm("], words := [["arm(args.0, self._0, self._1, self._2)"]] },
  { called := "gc_drain, the drain", program := fn_drainBeside, params := closure, watch := ["drain_pre("]
    words := [["drain_pre(args.0, self._0, self._1, self._2)"]] },
  { called := "arm", program := fn_arm, params := names ["par","pre","targets","files"], sets := ["_0"]
    watch := ["record_targets(","arm_fdes(","append_link_order_edges("]
    words := [["record_targets(files, pre, targets)","arm_fdes(par, pre, files, record_targets)","append_link_order_edges(par, files, arm_fdes.groups)","_0 := arm_fdes"]] },
  { called := "arm_fdes", program := fn_groups, params := names ["par","pre","files","target_of"], sets := ["_0"], watch := ["iter(","map(","collect("]
    words := [["iter(par, pre.fde_groups)","map(iter, closure{closure{files, target_of}, pre})","collect(map)",
      "_0 := ArmedFdes{groups: collect, start_stop: const false}"]] },
  { called := "arm_fdes, a group", program := fn_each, params := closure, watch := ["file(","group_fdes(","call("]
    words := [["file(args.0)","group_fdes(self._1, args.0)","call(self._0, {file, group_fdes})"]] },
  { called := "arm_fdes, its records", program := fn_group, params := closure, watch := ["arm_records(","get("]
    words := [["get(self._0, index(args.0))","arm_records(map_or, args.1, closure{self._1, args.0})"]] },
  { called := "gc_finish, the late roots", program := fn_finish, params := names ["par","early","inputs"], without := noAlias
    watch := ["exported_section_roots(","dynamic_reference_roots(","dynamic_list_roots(","script_keep_roots(","root_exports(","root_dynamic(",
      "marker_group(","named_roots("]
    words :=
      let dynamic := "dynamic_reference_roots(par, inputs.files, inputs.resolution, inputs.dynamic_globals)"
      let group := "marker_group(filter#1?.3, referrers)"
      let exports := s!"root_exports(filter#1?, inputs.resolution, inputs.version_script, {late})"
      let needed := s!"root_dynamic(filter#1?, inputs.dynamic_globals, {late})"
      each [[["exported_section_roots(par, inputs.files, inputs.resolution, inputs.version_script)"],[dynamic],
        [dynamic,"dynamic_list_roots(par, inputs.files, inputs.resolution, inputs.dynamic_list?, inputs.lld)"]],
      [[],["script_keep_roots(par, inputs.files, inputs.script?)"]],
      -- No markers, all of them rooted, or a group for them. LLD mode does not root exports.
      [[],[group],[exports],[exports,group],[needed],[needed,group]],
      [[s!"named_roots(collect, NamedSections\{files: inputs.files, resolution: inputs.resolution, markers: filter#1}, {late})"]]] },
  { called := "gc_finish, the marking", program := fn_finish, params := names ["par","early","inputs"], without := noAlias
    round := some "edges", upto := some "sweep_pre", tests := ["inputs.lld"], sets := ["start_stop"], more := some ("finish_marks",5)
    watch := ["push(early.fdes","new(","shared(","finish_marks(","sweep_gnu(","sweep_pre("]
    words := each [[["more := const false"]],[[],["push(early.fdes.groups, filter#2?)","start_stop := const true","more := const true"]],
      [["new(early.pre, early.targets, early.rings, inputs.files)","new(par, new#1, early.live)","shared(early.fdes)",
        "finish_marks(LateMarks{threads: new#2, live: early.live, files: inputs.files, resolution: inputs.resolution, " ++
        s!"discarded: inputs.discarded, scans: const 0usize}, {late}, early.fdes.groups, shared, early.worklist, [const false | const true], !inputs.lld)"]],
      [["inputs.lld = false",
        "sweep_gnu(par, early.pre, early.live, inputs.files, inputs.resolution, inputs.discarded, [PruneUnrooted | Retain])"],["inputs.lld = true"]],
      [["sweep_pre(par, early.pre, early.live, inputs.files, inputs.discarded)"]]] },
  -- Without an early start, the same calls run after the names are bound.
  { called := "collect_resolved", program := fn_after, params := names ["par","storage","pre","inputs","mode"], tests := ["mark_root"]
    watch := ["prepare_gc(","lookup(","sym_real_section(","new(","mark_root(","push(","gc_drain(","gc_finish("]
    words := each [[["prepare_gc(par, storage, inputs.files, pre, len(inputs.resolution.globals), {mode.0, is_some_and, inputs.relocatable, mode.1}, " ++
      "{FinalDefinitions{files: inputs.files, resolution: inputs.resolution}, collect_resolved}, inputs.discarded)","lookup(inputs.resolution, inputs.entry)"]],
      entry "inputs.files" "lookup?.2" ["gc_drain(par, prepare_gc, inputs.files)","gc_finish(par, prepare_gc, inputs)"]] }]

/-- Calls to functions of section GC that no view shows. They build or read a value, or run after the sweep. -/
def aside : List String := ["new","default","len","get","dense_idx","resolved","referrers","dead_globals","recorded_dead_globals",
  "sweep_link_order","referenced_link_order","into_parents"]

/-- Tests whose outcomes are exchanged, to see that the check then fails. -/
def faults : List (String × String) := [("prepare_gc","policy.0"),
  ("prepare_gc, the targets of a file",manyTargets),("prepare_gc, the targets of a file",manyWorkers),
  ("gc_early","mark_root"),("gc_finish, the marking","inputs.lld"),
  ("collect_resolved","mark_root")]

end GcCalls

def main : IO Unit := CallPaths.run "the drivers of section GC" GcCalls.items GcCalls.faults ["bald_gc"] GcCalls.aside
