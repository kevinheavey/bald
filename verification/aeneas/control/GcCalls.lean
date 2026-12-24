import Observe
import Control_bald_gc_mark
import Control_bald_gc_pre
import Control_bald_gc_unwind

/-!
The order in which section GC calls its proved parts, and what it hands them. The functions that do this start threads, so they
do not translate. Calls are found by name, and an argument is followed back through copies and borrows to the value that it
names. Block and local numbers do not appear.
-/
namespace GcCalls
open Aeneas.Control

def blocks (p : Program) : List (Nat × Block) := p.toList.zipIdx.filterMap fun (b,pc) => b.map (pc,·)
def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- An invocation without its type arguments, as the path and the arguments. -/
def parse (text : String) : List String × List String := Id.run do
  let mut path := ""
  let mut depth := 0
  let mut args : List String := []
  let mut arg := ""
  let mut inside := false
  let mut old := ' '
  for c in text.toList do
    if inside then
      if "([{<".contains c then depth := depth + 1
      if ")]}>".contains c && !(c == '>' && old == '-') then
        if depth == 0 then
          if arg != "" then args := args ++ [arg]
          break
        depth := depth - 1
      if c == ',' && depth == 0 then
        args := args ++ [arg]
        arg := ""
      else if !(c == ' ' && arg == "") then arg := arg.push c
    else if "[{<".contains c then depth := depth + 1
    else if "]}>".contains c then depth := if c == '>' && old == '-' then depth else depth - 1
    else if depth == 0 then
      if c == '(' then inside := true else path := path.push c
    old := c
  return ((path.splitOn "::").filter (· != ""), args)

def callName (text : String) : String := ((parse text).1.getLast?).getD ""

/-- What is written to a place as a whole. -/
def writes (p : Program) (place : String) : List (Bool × String) := (blocks p).flatMap fun (_,b) => b.ops.filterMap fun
  | .assign q v => if q == place then some (false,v) else none
  | .call q v => if q == place then some (true,v) else none
  | _ => none

def wrappers : List String := ["noretag ","uniq ","move ","copy ","read ","&two-phase-mut ","&mut ","&"]
def bare (text : String) : String := Id.run do
  let mut t := (text.splitOn " with_metadata(").headD text
  for _ in [0:4] do
    for w in wrappers do
      if t.startsWith w then t := (t.drop w.length).toString
  return t

/-- The local in a place, and the fields that the place goes through. References are left out. -/
def split (place : String) : String × String :=
  let t := (place.toList.filter fun c => !"()*".contains c)
  let base := t.takeWhile fun c => c == '_' || c.isAlphanum
  (String.ofList base,String.ofList (t.drop base.length))

/-- A list inside brackets, cut at the commas that are not inside of further ones. -/
def commas (text : String) : List String := (parse ("f(" ++ text ++ ")")).2

/-- What a value holds, if it is written out: a structure, a closure or a tuple. -/
def parts (v : String) : Option (String × List (String × String)) :=
  if v.startsWith "(" && v.endsWith ")" && !v.startsWith "(*" then
    some ("",(commas ((v.drop 1).dropEnd 1).toString).zipIdx.map fun (x,i) => (toString i,x))
  else match v.splitOn " { " with
    | path :: rest@(_ :: _) =>
      let last := if path.endsWith "}" then "closure" else ((path.splitOn "::").getLast?).getD path
      some (last,(commas ((" { ".intercalate rest).dropEnd 2).toString).map fun x =>
        match x.splitOn ": " with
        | f :: more => (f,": ".intercalate more)
        | [] => ("",x))
    | _ => none

def dropped : List (String × String) :=
  [(" as variant core::option::Option::Some._0","?"),(" as variant core::ops::control_flow::ControlFlow::Continue._0","?"),
   (" as variant bald_resolve_types::Definition::Section._0",".section")]

def operators : List String := ["panic.+","panic.-","panic.*","panic.<<",">=","<",">"]

/-- The value behind an operand: a parameter by the name in `params`, the result of a call, or a constant. If the function calls
something more than once, its results are numbered. `whole` shows also what a structure holds. -/
def origin (p : Program) (params : List (String × String)) (whole : Bool) : Nat → String → String
  | 0, t => t
  | k+1, t =>
    match operators.findSome? fun o => match t.splitOn s!" {o} " with | [a,b] => some (a,o,b) | _ => none with
    | some (a,o,b) => "(" ++ origin p params whole k a ++ s!" {(o.replace "panic." "")} " ++ origin p params whole k b ++ ")"
    | none =>
    let t := bare t
    if t.startsWith "cast<" || t.startsWith "unsize_cast<" then origin p params whole k ((parse t).2.headD "") else
    if t.startsWith "~" then "!" ++ origin p params whole k ((t.drop 2).toString.dropEnd 1).toString
    else
    let (base,fields) := split t
    -- An index is an operand of its own.
    let fields := match fields.splitOn "[" with
      | first :: rest => first ++ String.join (rest.map fun part => match part.splitOn "]" with
        | i :: more => "[" ++ origin p params whole k i ++ "]" ++ "]".intercalate more
        | [] => part)
      | [] => fields
    if !base.startsWith "_" then (if t.endsWith "}" || has t "{promoted_const}" then
      (((t.splitOn "::{promoted_const}").headD t |>.splitOn " {").headD t |>.splitOn "::").getLast?.getD t else t) else
    let value (v : String) (fields : String) : String := match parts v with
      | none => origin p params whole k v ++ fields
      | some (kind,ps) =>
        let read := (fields.splitOn ".").drop 1
        match ps.lookup (read.headD "") with
        | some x => origin p params whole k x ++ String.join (read.tail.map ("." ++ ·))
        | none => kind ++ "{" ++ (if whole then ", ".intercalate (ps.map fun (f,x) =>
            (if kind == "" || f.startsWith "_" then "" else f ++ ": ") ++ origin p params whole k x) else "") ++ "}" ++ fields
    match writes p base with
    | [] => (params.lookup base).getD base ++ fields
    | [(false,v)] => value v fields
    | [(true,v)] =>
      let (path,args) := parse v
      let f := (path.getLast?).getD ""
      if ["deref","deref_mut","branch","as_ref"].contains f then origin p params whole k (args.headD "") ++ fields
      else if ["len","index","is_empty"].contains f then f ++ "(" ++ ", ".intercalate (args.map (origin p params whole k)) ++ ")" ++ fields
      else
        let same := (blocks p).flatMap fun (_,b) => b.ops.filterMap fun
          | .call q w => if callName w == f then some q else none
          | _ => none
        f ++ (if same.length > 1 then s!"#{same.idxOf base + 1}" else "") ++ fields
    | several => "[" ++ " | ".intercalate (several.map fun
        | (true,v) => callName v
        | (false,v) => origin p params false k v).eraseDups ++ "]" ++ fields

def shorten (t : String) : String := dropped.foldl (fun t (a,b) => t.replace a b) t

def shown (p : Program) (params : List (String × String)) (text : String) : String :=
  let (path,args) := parse text
  shorten (((path.getLast?).getD "") ++ "(" ++ ", ".intercalate (args.map (origin p params true 14)) ++ ")")

/-- A function of Bald, and what to see of it. -/
structure Item where
  called : String
  program : Program
  params : List (String × String) := []
  /-- The calls to see, by how they start. -/
  watch : List String := []
  /-- Assignments to places that end like this. -/
  sets : List String := []
  /-- A variable to follow, set in `check`: the argument of the call in `more`. -/
  more : Option (String × Nat) := none
  flag : Option String := none
  /-- Tests to see, by the value that they look at. -/
  tests : List String := []
  /-- Outcomes of tests to leave out. -/
  without : List (String × String) := []
  /-- Start at the first call with this name, and end where control comes back to it. -/
  round : Option String := none
  /-- Stop after the first call with this name. -/
  upto : Option String := none
  /-- The words, each a list of calls in order. -/
  words : List (List String)

/-- All ways to take one word of each part, one after another. -/
def each : List (List (List String)) → List (List String)
  | [] => [[]]
  | part :: rest => part.flatMap fun w => (each rest).map (w ++ ·)

def Item.value (i : Item) (v : String) : String := match parts v with
  | none => shorten (origin i.program i.params true 14 v)
  | some (kind,ps) => kind ++ "{" ++ ", ".intercalate (ps.map fun (f,x) =>
      (if kind == "" || f.startsWith "_" then "" else f ++ ": ") ++ shorten (origin i.program i.params true 14 x)) ++ "}"

/-- The variable behind the operand of a call that `flag` names, by the start of the call and the number of the argument. -/
def Item.findFlag (i : Item) (call : String) (n : Nat) : Option String := do
  let args ← (blocks i.program).findSome? fun (_,b) => b.ops.findSome? fun
    | .call _ v => if callName v == call then some (parse v).2 else none
    | _ => none
  match writes i.program (split (bare (args.getD n ""))).1 with
  | [(false,v)] => some (split (bare v)).1
  | _ => none

def Item.events (i : Item) (b : Block) : List String := b.ops.filterMap fun
  | .call _ v =>
    let line := shown i.program i.params v
    if i.watch.any (line.startsWith ·) then some line else none
  | .assign q v => if i.flag.any (q == ·) then some ("more := " ++ i.value v) else
    let q := if q.startsWith "(*" then origin i.program i.params false 14 q else q
    i.sets.findSome? fun s => if q == s || q.endsWith ("." ++ s) then
      some (s ++ " := " ++ i.value v) else none
  | _ => none

def Item.edge (i : Item) (pc : Nat) (c : Choice) : Option (List String) :=
  let label := Observe.label c
  match i.program[pc]?.join with
  | some ⟨_,.switch test _ _⟩ =>
    let what := shorten (origin i.program i.params true 14 (match test with | .value t | .variant t => t))
    if label == "Break" || i.without.contains (what,label) then none
    else some (if i.tests.contains what then [what ++ " = " ++ label] else [])
  | _ => some []

def Item.find (i : Item) (f : String) : Option Nat := (blocks i.program).findSome? fun (pc,b) =>
  if b.ops.any (fun | .call _ v => callName v == f | _ => false) then some pc else none

def Item.view (i : Item) (events : Array (List String)) (edges : Array (List (Choice × Option (List String)))) : View String where
  entry := (i.round.bind i.find).getD 0
  stop pc := i.upto.bind i.find == some pc
  iteration := i.round.isSome
  emit pc _ := events[pc]?.getD []
  onEdge pc c := match (edges[pc]?.getD []).find? (·.1 == c) with | some (_,e) => e | none => some []

/-- Every path through the function gives one of the words, and every word belongs to a path. -/
def Item.check (i : Item) : Except String Unit := do
  for f in [i.round,i.upto].filterMap id do
    if (i.find f).isNone then throw s!"{i.called}: no call of {f}"
  let i := { i with flag := i.more.bind fun (f,n) => i.findFlag f n }
  let events := i.program.map fun b => (b.map i.events).getD []
  let edges := i.program.mapIdx fun pc b => (b.map fun b => b.exit.edges.map fun (c,_) => (c,i.edge pc c)).getD []
  let some actual := traces i.program (i.view events edges) 20000 | throw s!"{i.called}: the paths have no end"
  unless Observe.same actual i.words do
    throw (s!"{i.called}\n" ++ String.join ((actual.filter (!i.words.contains ·)).eraseDups.map fun w => s!"  found    {w}\n") ++
      String.join ((i.words.filter (!actual.contains ·)).map fun w => s!"  expected {w}\n"))
  for name in i.watch do
    unless i.words.any (·.any (·.startsWith name)) do throw s!"{i.called}: no call of {name}"

open Control_bald_gc_mark Control_bald_gc_pre Control_bald_gc_unwind

/-- The tables that the scan of a file fills. -/
def tables := "Writers{offsets: new#2, edges: new#3, referenced: new#4, collectable: new#5, pinned: new#6, fdes: new#7, personalities: new#8}"
/-- What the rest of `file_pre` makes of them. -/
def made := "FilePre{edges: renumber, referenced: new#4.words, rank: slice_zeroed#5, fdes: copy_slice#1, personalities: copy_slice#3, " ++
  "pinned: copy_slice#2, collectable: new#5.words}"
def finished : List String := ["finish(new#2, new#3)","group_companions(self._1, new#5.words)","renumber(finish?, new#4.words, slice_zeroed#5)",
  s!"call(self._2, \{self._1, {made}, const false})",s!"_0 := Ok\{{made}}"]

def names (ps : List String) : List (String × String) := ps.zipIdx.map fun (p,i) => (s!"_{i+1}",p)
/-- The parameters of a closure. -/
def closure := names ["self","args"]

/-- The entry point, as both starts of the marking root it: only a section that was not marked goes on the worklist. -/
def entry (files found : String) (last : List String) : List (List String) :=
  let look := s!"sym_real_section({files}[index({found}.section.file)], index({found}.section.sym))"
  let id := s!"new({found}.section.file, sym_real_section?)"
  [last,look :: last,[look,id,"mark_root(prepare_gc.live, new#1)","mark_root = false"] ++ last,
    [look,id,"mark_root(prepare_gc.live, new#1)","mark_root = true",id,"push(prepare_gc.worklist, new#2)"] ++ last]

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
  { called := "prepare_gc, the targets of a file", program := fn_targets, params := closure, sets := ["_0"], watch := ["file_targets("]
    words := [["file_targets(self._3, from_usize_unchecked, index(self._0, args.0.0), self._4, self._5, self._6, with_arena)","_0 := with_arena"]] },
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
        s!"discarded: inputs.discarded}, {late}, early.fdes.groups, shared, early.worklist, [const false | const true], !inputs.lld)"]],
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

/-- The calls to functions of section GC that neither a view nor `aside` names. -/
def unseen : List String := (items.flatMap fun i =>
  let watched := (items.filter (·.program == i.program)).flatMap (·.watch)
  (blocks i.program).flatMap fun (_,b) => b.ops.filterMap fun
    | .call _ v =>
      let name := callName v
      if ((parse v).1.headD "").startsWith "bald_gc" && !aside.contains name && !watched.any ((name ++ "(").startsWith ·) then
        some name else none
    | _ => none).eraseDups

/-- Tests whose outcomes are exchanged, to see that the check then fails. -/
def faults : List (String × String) := [("prepare_gc","policy.0"),("gc_early","mark_root"),("gc_finish, the marking","inputs.lld"),
  ("collect_resolved","mark_root")]

def Item.swapped (i : Item) (what : String) : IO Item := do
  let mut program := i.program
  for (pc,b) in blocks i.program do
    if let ⟨_,.switch (.value t) _ _⟩ := b then
      if shorten (origin i.program i.params true 14 t) == what then program ← Observe.swapped program pc
  return { i with program }

end GcCalls

open GcCalls in
def main : IO Unit := do
  unless unseen.isEmpty do throw (IO.userError s!"calls that no view shows: {unseen}")
  let mut paths := 0
  let mut wrong : List String := []
  for i in items do
    match i.check with
    | .ok _ => paths := paths + i.words.length
    | .error e => wrong := wrong ++ [e]
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))
  for (called,what) in faults do
    let some i := items.find? (·.called == called) | throw (IO.userError s!"no function {called}")
    if let .ok _ := (← i.swapped what).check then throw (IO.userError s!"{called}: exchanging the outcomes of {what} was not seen")
  IO.println s!"the drivers of section GC: {items.length} views with {paths} paths"
