import DriverWriterAbsent
import DriverWriterAbsentPair

/-! Instantiate the full call boundary on two real files. The template
is arbitrary, even its incoming guard fields. Only supply the layout
fields required by Site and the two absent frame IDs. In particular
this control cannot assume a missing interpreter or an empty IPLT. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterAbsent.Sample
open DriverProductionObserve.WriterShortcut
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

inductive Header | mk

instance : bald_output_header_layout.Foreign Header := by
  constructor
  case type18 => exact Std.U32
  all_goals first | exact Unit | exact fun _ => Unit

def view (ps : Places) (f : Nat) :
    Slice (bald_output_header_layout.bald_layout_placement.Placement (σ := Header)) :=
  .from ((List.range (extent f).val).map fun i =>
    ⟨(place ps f i).out_sec,(place ps f i).offset⟩)
    (by rw [List.length_map,List.length_range]; scalar_tac)

def template (x : Layout (σ := Header)) (out : OutSecs) (ps : Places) (eh : Option From.Id) :=
  { x with
    target := {x.target with arch := .X86_64, lld := false}
    dynamic := {x.dynamic with shared := false}
    relocations := {x.relocations with global_flags := .from flags.val flags.property}
    synthetic := {x.synthetic with eh_sec := eh, eh_hdr_sec := none}
    sections := {x.sections with
      outsecs := .from ((rows out).val.map DriverAddressPass.output)
        (by rw [List.length_map]; exact (rows out).property)
      order := .from order.val order.property
      placements := .from [view ps 0,view ps 1] (by scalar_tac)} }

theorem oneView (ps : Places) (out : OutSecs) (f j : Nat) :
    ((view ps f).val[j]?).map (fun v => (v.out_sec,v.offset)) =
      ((stage out ps).placements f j).map (fun v => (v.out_sec,v.offset)) := by
  by_cases lt : j < (extent f).val
  · simp [view,stage,lt]
  · simp [view,stage,lt]

theorem site (s : BaldStage.Settings) (x : Layout (σ := Header)) (eh : Option From.Id)
    {out ps} (run : classified out ps) :
    letI := readers (stage out ps)
    Site (program s) (job (secFlags out)) flags files out ps (stage out ps) order
      (rows out) (template x out ps eh) := by
  let _ := readers (stage out ps)
  refine ⟨rfl,chosen s,rfl,run,placed run,rfl,schedule _ _ s (inside run),?_,rfl,?_,?_,?_,
    DriverNoInterpreter.preserved _,?_,ordered run,?_,rfl,rfl,rfl⟩
  · refine ⟨rfl,?_⟩
    intro i hi j
    rcases two hi with rfl | rfl
    · exact oneView ps out 0 j
    · exact oneView ps out 1 j
  · intro i _
    simp [job,secFlags,over,slice_val]
  · intro i hi j
    rcases two hi with rfl | rfl <;> rfl
  · intro i hi r idx
    rcases two hi with rfl | rfl
    · obtain rfl := ParseRun.same (idx.symm.trans (show _ = ok ⟨0#usize,8#usize⟩ from rfl))
      exact ⟨rfl,rfl⟩
    · obtain rfl := ParseRun.same (idx.symm.trans (show _ = ok ⟨0#usize,6#usize⟩ from rfl))
      exact ⟨rfl,rfl⟩
  · simp [template]
  · simp [template]

def calls (result : Except Nat Unit) (post : ByteArray) : CallsAt Unit ByteArray Nat Nat :=
  ⟨id,fun _ _ => (result,post),fun _ => 17⟩

/-- The foreign content callback may fail after writing. Test successful
and failed content at once, preserving an arbitrary post-borrow slice.
The nonzero default token makes confusion with the error observable. -/
theorem pair (s : BaldStage.Settings) (x : Layout (σ := Header)) (a : Options Unit) :
    ∃ out ps,
      letI := readers (stage out ps)
      classified out ps ∧
      ∃ y, Reached (program s) (job (secFlags out)) flags files IfuncSlots.Example.led out a
        (template x out ps none) y ∧ Absent (fields y) ∧
        ∀ serial z post (result : Except Nat Unit),
          execute (fields y) serial (calls result post) () z =
            some (shortcut,.returned ((result,.ok 17),post)) := by
  obtain ⟨out,ps,run⟩ := DriverNoInterpreter.Pair.serial
  let _ := readers (stage out ps)
  have h := site s x none run
  obtain ⟨y,reached,three,_,copy⟩ := production h IfuncSlots.Example.led a
  have no : Absent (fields y) := three.absent (ids := (none,none)) rfl copy
  refine ⟨out,ps,run,y,reached,no,?_⟩
  intro serial z post result
  exact DriverProductionObserve.WriterShortcut.write_sections _ _ _ _ _
    no.info no.ifunc no.interp no.eh

theorem frame (s : BaldStage.Settings) (x : Layout (σ := Header)) (a : Options Unit) (id : From.Id) :
    ∃ out ps,
      letI := readers (stage out ps)
      ∃ y, Reached (program s) (job (secFlags out)) flags files IfuncSlots.Example.led out a
        (template x out ps (some id)) y ∧ Three y ∧ ¬ Absent (fields y) := by
  obtain ⟨out,ps,run⟩ := DriverNoInterpreter.Pair.serial
  let _ := readers (stage out ps)
  have h := site s x (some id) run
  obtain ⟨y,reached,three,_,copy⟩ := production h IfuncSlots.Example.led a
  exact ⟨out,ps,y,reached,three,(frameJoin y id copy false () (calls (.ok ()) .empty) .empty).1⟩

theorem noObservation (x : Layout (σ := Header)) :
    dynamic x none = none ∧ restore (some 3) (some (some ())) = some (some 3) ∧
      restore (some 3) (some none) = some none := ⟨rfl,rfl,rfl⟩

/-- Concrete inhabitants of the unused layout fields and the remaining
call arguments. No header/address validity claim about this template. -/
def seed : Layout (σ := Header) := by
  repeat' first
  | exact none
  | exact false
  | exact ()
  | exact .new _
  | exact 0#usize
  | exact 0#u64
  | exact 0#u32
  | exact 0#u16
  | exact 0#u8
  | exact ⟨[]⟩
  | constructor!

def settings : BaldStage.Settings :=
  ⟨LinkReserved.ascii "_start",[],[],false,false,{},DriverRouteEvidence.Witness.args⟩

def options : Options Unit :=
  ⟨fun _ => false,false,true,fun _ => false,⟨⟨false,false⟩,false,false,false,false⟩,
    .Normal,false,.new _,(0#u64,0#u64),false⟩

theorem exhibited :
    ∃ out ps,
      letI := readers (stage out ps)
      classified out ps ∧
      ∃ y, Reached (program settings) (job (secFlags out)) flags files IfuncSlots.Example.led out options
        (template seed out ps none) y ∧ Absent (fields y) ∧
        ∀ serial z post (result : Except Nat Unit),
          execute (fields y) serial (calls result post) () z =
            some (shortcut,.returned ((result,.ok 17),post)) :=
  pair settings seed options

/-- Both objects are quiet. Swapping their jobs still violates the
occurrence constraint, even with the original flag vector. -/
theorem swapped (out ps) :
    letI := readers (stage out ps)
    ¬ DriverProductionSlots.Scheduled (program settings)
      (fun i => job (secFlags out) (1-i)) flags false := by
  let _ := readers (stage out ps)
  intro h
  have index := (h.inputs 0 (by change 0 < 2; decide)).1
  exact Nat.one_ne_zero index

#print axioms exhibited
#print axioms swapped
#print axioms oneView
#print axioms site
#print axioms pair
#print axioms frame
#print axioms noObservation
end LinkReference.Equivalence.DriverWriterAbsent.Sample
