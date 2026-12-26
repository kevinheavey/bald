import DriverGraph
import LinkRoutesMir
import Control_bald_elf_driver
import Control_bald_elf_prepare
import Control_bald_elf_archive_prepare
import Control_bald_resolve_comdat
import Control_bald_elf_finish
import Control_bald_elf_finish_resolution
import Control_bald_elf_header_symbols
import Control_bald_layout
import Control_bald_layout_settle
import Control_bald_script_type_choices
import Control_bald_elf_replan
import Control_bald_output

namespace DriverPaths
open Aeneas.Control DriverGraph LinkRoutes LinkSchedule
abbrev L := DriverGraph.Label Fn
abbrev T := DriverGraph.Site Fn
abbrev Sp := DriverGraph.Spec Fn

def did (c : Call) : L := .event (.call c (some true))
def seen (c : Call) : L := .event (.call c none)
def runs (f : Fn) : L := .event (.enter f none)
def both (f g : Fn) : L := .event (.fork f none g none)
def res (f : Fn) (part := "") : List (String × (Call ⊕ Fn)) := [(part,.inr f)]
def cres (c : Call) (part := "") : List (String × (Call ⊕ Fn)) := [(part,.inl c)]
/-- A call that does the work of a stage and can fail. -/
def step (callee : String) (c : Call) : T := { callee, labels := [seen c], results := cres c }
def sure (callee : String) (c : Call) : T := { callee, labels := [did c] }
def enter (callee : String) (f : Fn) : T := { callee, labels := [runs f], results := res f }
def exit_ (callee reason : String) : T := { callee, labels := [.leave reason] }

def markName : Marking → String | .off => "off" | .after => "after" | .early => "early"
def readyName : Ready → String | .nothing => "nothing" | .classes => "classes" | .sections => "sections"
def readies : List Ready := [.nothing,.classes,.sections]
def routes : List (Marking × Ready) := [Marking.off,.after,.early].flatMap fun m => readies.map (m,·)

def path (ps : List (String × Program)) (n : Nat) : String := ident (ps.getD n ("",#[])).1

/-- A function's program, its index in the list of its crate, and what to look for. -/
structure Item where
  fn : Fn
  program : Program
  spec : Sp
  route : List (String × String) := []
  must : List (String × String × String) := []

def driver (paths : List (Fn × String)) : List Item := open Control_bald_elf_driver in [
  ⟨.link,fn_link,{ paths, sites := [enter "::link_inner<" .linkInner] },[],[]⟩,
  ⟨.linkInner,fn_linkInner,{ paths, sites := [
    { enter "::link_full_two_stage<" .twoStage with count := 2 },
    { callee := "::fast_relink<", onSome := [.leave "the last output can be repaired"] },
    enter "}::install<" .runFull, enter "}::call_mut<" .runFull, enter "}::scope<" .scopeFull] },[],[]⟩,
  ⟨.runFull,fn_runFull,{ paths, sites := [enter "::link_full<" .full] },[],[]⟩,
  ⟨.scopeFull,fn_scopeFull,{ paths, sites := [enter "}::call_mut<" .runFull] },[],[]⟩,
  ⟨.full,fn_full,{ paths, sites := [step "::expand_inputs<" .openInputs,
    enter "}::install<" .fullExpanded, enter "}::call_once<" .fullExpanded] },[],[]⟩,
  ⟨.fullExpanded,fn_fullExpanded,{ paths, sites := [enter "::link_expanded<" .expanded] },[],[]⟩,
  ⟨.twoStage,fn_twoStage,{ paths, sites := [
    { callee := "::fast_relink<", onSome := [.leave "the last output can be repaired"], count := 2 },
    { enter "}::install<" .expand with results := res .expand ".1" },
    enter "}::install<" .twoStageExpanded] },[],[]⟩,
  ⟨.expand,fn_expand,{ paths, kind := .bundle false, sites := [{ step "::expand_inputs<" .openInputs with results := [] }] },[],[]⟩,
  ⟨.twoStageExpanded,fn_twoStageExpanded,{ paths, sites := [enter "::link_expanded<" .expanded] },[],[]⟩,
  ⟨.expanded,fn_expanded,{ paths, sites := [enter "}::call_once<" .expandedRun, enter "}::in_place_scope<" .expandedScope] },[],[]⟩,
  ⟨.expandedScope,fn_expandedScope,{ paths, sites := [enter "}::call_once<" .expandedRun] },[],[]⟩] ++
  routes.map fun (m,r) => ⟨.expandedRun,Control_bald_elf_driver.fn_expandedRun,{ paths, sites := [enter "::prepare_link_expanded<" .prepare,
    enter "::finish_link_expanded<" (.finish m r)] },[],[]⟩

def preparing (paths : List (Fn × String)) : List Item := [
  ⟨.prepare,Control_bald_elf_prepare.fn_prepare,{ paths, sites := [enter "::prepare_raw<" .raw, enter "::prepare_loaded<" .loaded,
    exit_ "bald_link_lto::run<" "bitcode", { callee := "::and_then<", returned := some true }] },[],[]⟩,
  ⟨.raw,Control_bald_elf_archive_prepare.fn_raw,{ paths, sites := [enter "::prepare_population<" .population] },[],[]⟩,
  ⟨.loaded,Control_bald_elf_archive_prepare.fn_loaded,{ paths, sites := [enter "::prepare_population<" .population] },[],[]⟩,
  ⟨.population,Control_bald_elf_archive_prepare.fn_population,{ paths, sites := [
    { callee := "bald_elf_archive_reuse::Plan, bald_elf_archive_reuse::Selection", onSome := [.leave "the last selection can be repeated"] },
    enter "}::call_mut<" .select, { enter "::join<" .selectBeside with results := res .selectBeside ".0" },
    step "::call_once" .parse] },[],[]⟩,
  ⟨.select,Control_bald_elf_archive_prepare.fn_select,{ paths, sites := [
    { callee := "bald_resolve_extract_onepass::select<", onSome := [did .select] }, step "TraitClause2<*>::call<" .select] },[],[]⟩,
  ⟨.selectBeside,Control_bald_elf_archive_prepare.fn_selectBeside,{ paths, sites := [enter "}::call_mut<" .select] },[],[]⟩]

def finishing (paths : List (Fn × String)) : List Item := open Control_bald_elf_finish in
  (routes.map fun (m,r) => ⟨.finish m r,fn_finish,{ paths, sites := [
    { callee := "::dedup_comdats<", labels := [both .comdat (.beside m)], results := [(".0",.inr .comdat),(".1.0",.inr (.beside m)),(".1.1",.inr (.beside m))], partial_ := [".1.0"] },
    enter "bald_elf_finish_resolution::resolution::run<" (.run m r),
    { enter "}::call_mut<" (.layout r) with avoids := some "::drop_patch_room<" },
    { exit_ "}::call_mut<" "a second layout without room for patches" with follows := some "::drop_patch_room<" },
    exit_ "::zero_to_bss<" "--zero-to-bss", exit_ "bald_elf_section_edits::discard_sections<" "--discard-section",
    exit_ "::align_icf_members<" "edited inputs", exit_ "bald_elf_finish_relocatable::finish<" "-r",
    exit_ "::compress_sections_with_sources<" "compressed sections", exit_ "}::bytes_mut<" "--oformat",
    exit_ "::post_process_debug_with_sources<" "split debug information", exit_ "::import_library<" "an import library",
    { enter "::join<" .write with results := res .write ".0" }, { enter "::join<" .writeWide with results := res .writeWide ".0" }] },[],[]⟩) ++
  [Marking.off,.after,.early].map (fun m => ⟨.beside m,fn_beside,{ paths, kind := .bundle false, sites := [
      { callee := "bald_join::join<", labels := [both .globals (.edges m)] }] },[],[]⟩) ++
  [Marking.off,.after,.early].map (fun m => ⟨.edges m,fn_edges,{ paths, sites := [step "bald_gc_pre::precompute<" .edges, step "::precompute_pipelined<" .edges], tests := [("gc_sections","gc")] },[("gc",if m == .off then "false" else "true")],[]⟩) ++ [
  ⟨.globals,fn_globals,{ paths, sites := [step "::resolve_phase1<" .globals] },[],[]⟩,
  ⟨.write,fn_write,{ paths, sites := [enter "bald_elf_replan::write_retaining<" .replan] },[],[]⟩,
  ⟨.writeWide,fn_writeWide,{ paths, sites := [enter "}::install_in<" .write] },[],[]⟩]

def resolving (paths : List (Fn × String)) : List Item := open Control_bald_elf_finish_resolution in
  (routes.map fun (m,r) => ⟨.run m r,fn_run,{ paths, sites := [
    { callee := "bald_join::join<", labels := [both (.resolve m) (.classify r)], results := [(".0",.inr (.resolve m)),(".1",.inr (.classify r))] },
    { enter "}::call_mut<" .bind with count := 2 },
    step "bald_gc_mark::gc_finish<" .finishMarks, step "::collect_after_resolve<" .collect,
    { callee := "bald_memory_advice::metadata_resolved", labels := [.fact "mark" "off",did .keepAll], avoids := some "bald_script_gc_roots::roots<" },
    step "::diagnose_live_undefined<" .undefined], arms := [("ResolveArm::GcOverlapped",.fact "mark" "early"),("ResolveArm::GcAfterResolve",.fact "mark" "after"),
      ("ResolveArm::WithoutGc",.fact "mark" "off"),("GcMarking::Early",.fact "mark" "early"),("GcMarking::AfterResolve",.fact "mark" "after")] },
    [("mark",markName m)],[]⟩) ++
  [Marking.off,.after,.early].map (fun m => ⟨.resolve m,fn_resolve,{ paths, sites := [sure "::resolve_mid<" .winners, sure "::gc_early<" .markEarly,
      { callee := "}::join<", labels := [.event (.fork .bindBeside none .drain (some true))], results := res .bindBeside ".0" }], arms := [("GcWork::Ready",.fact "gc" "true"),("GcWork::Disabled",.fact "gc" "false")], assigns := [("ResolveArm::GcOverlapped {",.fact "mark" "early"),("ResolveArm::GcAfterResolve {",.fact "mark" "after"),("ResolveArm::WithoutGc {",.fact "mark" "off")] },
      [("mark",markName m),("gc",toString (m != .off))],[("mark",markName m,"")]⟩) ++
  readies.map (fun r => ⟨.classify r,fn_classify,{ paths, sites := [{ step "::classify_all<" .classify with labels := [.fact "classified" "yes",seen .classify] }, step "::bin_core<" .binEarly], assigns := [("PreLayout::Core {",.fact "ready" "sections"),("PreLayout::Pre {",.fact "ready" "classes")] },
      [("ready",readyName r)],("classified","yes","sections without classes") :: if r == .nothing then [] else [("ready",readyName r,"")]⟩) ++ [
  ⟨.bind,fn_bind,{ paths, sites := [step "::resolve_finish<" .bind] },[],[]⟩,
  ⟨.bindBeside,fn_bindBeside,{ paths, sites := [enter "}::call_mut<" .bind] },[],[]⟩,
  ⟨.drain,fn_drain,{ paths, kind := .plain, sites := [sure "::gc_drain<" .drain] },[],[]⟩]
end DriverPaths
namespace DriverPaths
open Aeneas.Control DriverGraph LinkRoutes LinkSchedule

def laying (paths : List (Fn × String)) : List Item := open Control_bald_layout in
  let spec := fun (sites : List T) => ({ paths, sites } : Sp)
  readies.flatMap (fun r => [
    ⟨.layout r,Control_bald_elf_finish.fn_layout,spec [enter "bald_elf_header_symbols::compute<" (.headed r)],[],[]⟩,
    ⟨.headed r,Control_bald_elf_header_symbols.fn_compute,spec [enter "bald_layout::compute<" (.compute r),
      { callee := "::compute_optional<", labels := [.leave "an image without a header, or a script"] }],[],[]⟩,
    ⟨.once r,fn_once,spec [{ enter "::settle<" (.settleTypes r) with supplies := [.planned r] },
      exit_ "bald_layout::compute_apart<" "script strings past 4 GiB"],[],[]⟩,
    ⟨.settleTypes r,Control_bald_script_type_choices.fn_settleTypes,spec [{ callee := "TraitClause1<*>::call_mut<", parameter := true, labels := [runs (.planned r)], results := res (.planned r), returned := some true },
      { callee := "TraitClause1<*>::call_mut<", labels := [.leave "a script whose symbols change type"], returned := some false }],[],[]⟩,
    ⟨.planned r,fn_planned,spec [enter "}::compute<" (.rounds r)],[],[]⟩,
    ⟨.rounds r,fn_rounds,spec [enter "}::compute_inner<" (.round r), { enter "::settle<" .settle with follows := some "}::compute_inner<", supplies := [.relayout] },
      { enter "::settle<" .settle with follows := some "}::prepare<", supplies := [.repacked] },
      enter "}::prepare<" (.opening r), step "::relr_size<" .assign,
      { callee := "::set_relr_size<", labels := [did .again,did .bin,did .references,did .scan,did .place,did .shape,did .frames] },
      enter "}::call<" .closing],[],[]⟩,
    ⟨.opening r,fn_opening,spec [enter "}::prepare_base<" (.prepareBase r), step "::prepare_tail<" .frames],[],[]⟩,
    ⟨.round r,fn_round,spec [enter "}::prepare_base<" (.prepareBase r),
      { callee := "}::replayable_copy<", labels := [did .bin,did .references,did .scan,did .place,did .shape], avoids := some "}::prepare_base<" },
      step "::prepare_tail<" .frames, enter "}::finish<" .assign, exit_ "}::compute_retry<" "another architecture, or --optimize-bb-jumps"],[],[]⟩,
    ⟨.prepareBase r,fn_prepareBase,spec [
      { callee := "}::call<", labels := [did .bin,did .place], avoids := some "bald_join::ordered<" },
      step "::scan_prepare<" .references, step "::scan_pre<" .scan,
      { callee := "bald_join::join<", labels := [both (.binning r) .references], results := [(".0",.inr (.binning r)),(".1",.inr .references)] },
      { callee := "bald_join::ordered<", labels := [both .placing .scanning], results := [(".0",.inr .placing),(".1",.inr .scanning)] },
      { step "::prepare_shape<" .shape with count := 2 }],[],[]⟩,
    ⟨.binning r,fn_binning,{ spec [step "::bin_core<" .bin] with arms := [("PreLayout::Core",.fact "ready" "sections"),("PreLayout::Core",did .takeBin),("PreLayout::Pre",.fact "ready" "classes")] },
      [("ready",readyName r)],[]⟩]) ++ [
  ⟨.relayout,fn_relayout,spec [enter "}::compute_inner<" (.round .nothing)],[],[]⟩,
  ⟨.repacked,fn_repacked,spec [enter "}::compute_inner<" (.round .nothing)],[],[]⟩,
  ⟨.closing,fn_closing,spec [enter "}::finish<" .assign],[],[]⟩,
  ⟨.references,fn_references,spec [step "::scan_prepare<" .references],[],[]⟩,
  ⟨.placing,fn_placing,spec [step "::bin_finish<" .place],[],[]⟩,
  ⟨.scanning,fn_scanning,spec [step "::scan_pre<" .scan],[],[]⟩,
  ⟨.assign,fn_assign,spec [step "::assign_addresses<" .assign],[],[]⟩]

/-- The two functions with a loop: the call at the start of a round, and the function that stands for a round. -/
def loops (paths : List (Fn × String)) : List (Item × String × Fn) :=
  readies.map (fun r => (⟨.compute r,Control_bald_layout.fn_compute,{ paths, closing := [did .settled], sites := [
      { enter "bald_layout::compute_impl<" (.once r) with avoids := some "::extend_far_targets<" },
      { callee := "bald_layout::compute_impl<", labels := [did .again,runs (.once .nothing)], results := res (.once .nothing), follows := some "::extend_far_targets<", avoids := some "bald_layout::plan_tocs<" },
      { exit_ "bald_layout::compute_impl<" "several TOCs" with follows := some "bald_layout::plan_tocs<" },
      exit_ "bald_branch_chain::optimize<" "--branch-to-branch", exit_ "preflight::discarded<" "--noinhibit-exec"] },[],[]⟩,"::extend_far_targets<",.farRound)) ++
  [(⟨.settle,Control_bald_layout_settle.fn_settle,{ paths, sites := [
      { callee := "TraitClause0<*>::call_mut<", parameter := true, labels := [did .again,runs .relayout], results := res .relayout }] },[],[]⟩,"absolute::addresses",.settleRound)]

def writing (paths : List (Fn × String)) : List Item := open Control_bald_output in
  let spec := fun (sites : List T) => ({ paths, sites } : Sp)
  let parts := fun (foreign : Bool) (sites : List T) => ({ paths, sites, kind := .bundle foreign } : Sp)
  let run := fun (callee : String) (f : Fn) => ({ callee, labels := [runs f] } : T)
  [false,true].flatMap (fun h => let route := [("hash",toString h)]; [
    ⟨.writeFile h,fn_inner,{ spec [sure "bald_output_prepare::map_output<" .extent,
      { enter "}::in_place_scope<" (.scoped h) with results := res (.scoped h) ".1" },
      step "::write_elf_headers<" .headers, sure "::write_build_id<" .identify] with tests := [(".hash_id","hash")] },route,[]⟩,
    ⟨.scoped h,fn_scoped,parts true [run "::write_parallel<" (.threads h)],[],[]⟩,
    ⟨.threads h,fn_threads,spec [{ callee := "bald_join::join<", labels := [both (.image h) .tables], results := [(".0.0",.inr (.image h)),(".0.1",.inr (.image h)),(".1",.inr .tables)], partial_ := [".0.0"] }],[],[]⟩,
    ⟨.image h,fn_image,{ parts true [run "}::call<" .sections, { callee := "bald_join::join<", labels := [both .sectionsBeside .edits] },
      { callee := "::write_elf_headers<", labels := [seen .headers], results := cres .headers }] with guards := [("::write_elf_headers<","hash")] },route,if h then [("hash","true","")] else []⟩]) ++ [
  ⟨.retaining,fn_retaining,spec [enter "::write_inner<" (.writeFile false)],[],[]⟩,
  ⟨.retaining,fn_retaining,spec [enter "::write_inner<" (.writeFile true)],[],[]⟩,
  ⟨.replan,Control_bald_elf_replan.fn_replan,spec [enter "bald_output::write_retaining<" .retaining],[],[]⟩,
  ⟨.sectionsBeside,fn_sectionsBeside,parts false [run "}::call<" .sections],[],[]⟩,
  ⟨.edits,fn_edits,{ paths, kind := .plain },[],[]⟩,
  ⟨.sections,fn_sections,parts false [
    { callee := "}::call<", labels := [runs .contentSide,did .dynamic,did .unwind] },
    { callee := "::serial_with<", labels := [both .contentSerial .bothSerial] },
    { callee := "}::join<", labels := [both .contentShared .bothShared] }],[],[]⟩,
  ⟨.contentSerial,fn_contentSerial,parts false [run "}::call<" .contentSide],[],[]⟩,
  ⟨.contentShared,fn_contentShared,parts false [run "}::call<" .contentSide],[],[]⟩,
  ⟨.bothSerial,fn_bothSerial,parts false [{ callee := "::serial_with<", labels := [both .dynamicSerial .unwindSerial] }],[],[]⟩,
  ⟨.bothShared,fn_bothShared,parts false [{ callee := "}::join<", labels := [both .dynamicShared .unwindShared] },
    { callee := "}::call<", labels := [runs .dynamicShared,did .unwind] }, { callee := "}::call<", labels := [did .dynamic,runs .unwindShared] }],[],[]⟩,
  ⟨.dynamicSerial,fn_dynamicSerial,parts false [run "}::call<" .dynamicSide],[],[]⟩,
  ⟨.dynamicShared,fn_dynamicShared,parts false [run "}::call<" .dynamicSide],[],[]⟩,
  ⟨.unwindSerial,fn_unwindSerial,parts false [run "}::call<" .unwindSide],[],[]⟩,
  ⟨.unwindShared,fn_unwindShared,parts false [run "}::call<" .unwindSide],[],[]⟩,
  ⟨.contentSide,fn_contentSide,spec [step "::write_content<" .contents],[],[]⟩,
  ⟨.dynamicSide,fn_dynamicSide,spec [step "ordered::write<" .dynamic],[],[]⟩,
  ⟨.unwindSide,fn_unwindSide,spec [step "::write_eh_frame<" .unwind],[],[]⟩,
  ⟨.tables,fn_tail,spec [step "::write_tail<" .tables],[],[]⟩]

def alls : List Marking := [.off,.after,.early]
def everyFinish (f : Marking → Ready → Fn) : List Fn := routes.map fun (m,r) => f m r

/-- The functions in the order of the manifest. -/
def named (ps : List (String × Program)) (fs : List (List Fn)) : List (Fn × String) :=
  (ps.zip fs).flatMap fun (p,f) => f.map (·,ident p.1)

def paths : List (Fn × String) :=
  named Control_bald_elf_driver.programs [[.link],[.linkInner],[.runFull],[.scopeFull],[.full],[.fullExpanded],[.twoStage],[.expand],
    [.twoStageExpanded],[.expanded],[.expandedRun],[.expandedScope]] ++
  named Control_bald_elf_prepare.programs [[.prepare]] ++
  named Control_bald_elf_archive_prepare.programs [[.raw],[.loaded],[.population],[.select],[.selectBeside]] ++
  named Control_bald_elf_finish.programs [everyFinish .finish,alls.map .beside,[.globals],alls.map .edges,readies.map .layout,[.write],[.writeWide]] ++
  named Control_bald_elf_finish_resolution.programs [everyFinish .run,[.bind],alls.map .resolve,readies.map .classify,[.bindBeside],[.drain]] ++
  named Control_bald_layout.programs [[],readies.map .once,readies.map .planned,[],[],[.repacked],[.closing],[.relayout],[],[],readies.map .binning,[.references],[.placing],[.scanning],[]] ++
  named Control_bald_elf_replan.programs [[.replan]] ++
  named Control_bald_output.programs [[.retaining],[],[],[],[.dynamicSide],[.unwindSide],[.contentSide],[.sections],[.tables],[.image false,.image true],
    [.scoped false,.scoped true],[.contentSerial],[.bothSerial],[.dynamicSerial],[.unwindSerial],[.contentShared],[.bothShared],[.dynamicShared],[.unwindShared],
    [.sectionsBeside],[.edits]]

/-- All functions of the table. -/
def every : List Fn := [.link,.linkInner,.runFull,.scopeFull,.full,.fullExpanded,.twoStage,.expand,.twoStageExpanded,.expanded,.expandedRun,
    .expandedScope,.prepare,.raw,.loaded,.population,.select,.selectBeside,.comdat,.globals,.bind,.bindBeside,.drain,.farRound,.settle,
    .settleRound,.relayout,.references,.placing,.scanning,.assign,.closing,.repacked,.write,.writeWide,.replan,.retaining,.sectionsBeside,.edits,.sections,
    .contentSerial,.contentShared,.contentSide,.bothSerial,.bothShared,.dynamicSerial,.dynamicShared,.dynamicSide,.unwindSerial,
    .unwindShared,.unwindSide,.tables] ++
  alls.flatMap (fun m => [.beside m,.edges m,.resolve m]) ++ alls.flatMap (fun m => readies.flatMap fun r => [.finish m r,.run m r]) ++
  readies.flatMap (fun r => [.classify r,.layout r,.headed r,.compute r,.once r,.settleTypes r,.planned r,.rounds r,.opening r,.round r,.prepareBase r,.binning r]) ++
  [false,true].flatMap (fun h => [.writeFile h,.scoped h,.threads h,.image h])

theorem every_mem (f : Fn) : f ∈ every := by
  cases f <;> (try rename_i a <;> cases a) <;> (try rename_i a <;> cases a) <;> decide

/-- A path of the program that the table does not have, or the other way round. -/
def differs (name : String) (found : List Path) (table : List Path) : IO Unit := do
  let extra := found.filter (!table.contains ·)
  let missing := table.filter (!found.contains ·)
  unless extra.isEmpty && missing.isEmpty do
    throw (IO.userError s!"{name}\nnot in the table: {repr extra}\nnot in the program: {repr missing}")

/-- COMDAT selection runs its other job once, on both of its ways. -/
def comdat : IO Unit := do
  let (found,_) ← words "comdat" Control_bald_resolve_comdat.fn_comdat { kind := .bundle false, sites := [
    { callee := "TraitClause1<*>::call_once", labels := [runs .globals] },
    { callee := "}::in_place_scope_fifo<", labels := [runs .globals] }] }
  differs "comdat" found [⟨[.enter .globals (some true)],true⟩,⟨[.enter .globals (some false)],false⟩]

def items : List Item := driver paths ++ preparing paths ++ finishing paths ++ resolving paths ++ laying paths ++ writing paths

/-- Exchange the two ways of a test with such an arm. The table must notice. -/
def swapped (p : Program) (arm : String) : Program := p.map fun
  | some b => match b.exit with
    | .switch t [(x,a),(y,c)] none => if x.endsWith arm || y.endsWith arm then some { b with exit := .switch t [(x,c),(y,a)] none } else some b
    | _ => some b
  | none => none

/-- Compare one function with the table. The answer is the list of its exits. -/
def compare (f : Fn) : IO (List String) := do
  if f == .comdat then
    comdat
    return []
  let name := toString (repr f)
  let mut found : List Path := []
  let mut reasons : List String := []
  let mut seen := false
  for i in items do
    if i.fn == f then
      let (ws,out) ← words name i.program i.spec i.route i.must
      found := found ++ ws
      reasons := reasons ++ out
      seen := true
  for (i,head,body) in loops paths do
    if i.fn == f || body == f then
      let parts ← looped name i.program i.spec head
      let (whole,round) := loopWords i.spec body parts
      found := found ++ (if i.fn == f then whole else round)
      reasons := reasons ++ parts.2.2.2.2
      seen := true
  unless seen do throw (IO.userError s!"{name} is not checked")
  if found.isEmpty then throw (IO.userError s!"{name} has no path")
  differs name found (table f)
  return reasons

def run (pick : Fn → Bool) (complete : Bool) : IO Unit := do
  let mut reasons : List String := []
  let mut faults : List String := []
  for f in every do
    if pick f then
      try reasons := reasons ++ (← compare f)
      catch e => faults := faults ++ [toString e]
  unless faults.isEmpty do throw (IO.userError ("\n\n".intercalate faults))
  if complete then
    unless reasons.all exits.contains && exits.all reasons.contains do
      throw (IO.userError s!"the driver leaves the covered links for {repr reasons.eraseDups}")
    -- Faults that the comparison has to find.
    for (f,arm) in [(Fn.run .after .classes,"GcMarking::Early"),(.binning .sections,"PreLayout::Core"),(.resolve .early,"GcWork::Ready")] do
      for i in items do
        if i.fn == f then
          let ok ← try
              let (ws,_) ← words "fault" (swapped i.program arm) i.spec i.route i.must
              differs "fault" ws (table f)
              pure true
            catch _ => pure false
          if ok then throw (IO.userError s!"exchanging {arm} in {repr f} goes unnoticed")
end DriverPaths

/-- With arguments, check only the functions whose names contain one of them. -/
def main (args : List String) : IO Unit := do
  DriverPaths.run (fun f => args.isEmpty || args.any (DriverGraph.has (toString (repr f)))) args.isEmpty
  IO.println "The words of Bald's driver agree with its compiled control flow."
