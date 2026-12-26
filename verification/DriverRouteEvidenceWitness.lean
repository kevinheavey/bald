import DriverRouteEvidence
import DriverRouteEvidenceCommand
import DriverWitness

/-! A fixed-address command in the claim, and one complete model run for
it. The model reads both files and checks the ELF magic, then uses
trivial stages, including an empty output. This tests consistency of
the route hypotheses, not correctness of an ELF image or execution of Rust. -/
namespace LinkReference.Equivalence.DriverRouteEvidence.Witness
open LinkRoutes LinkSchedule
open CoreLink (Files)
open DriverWitness (follow pick passes follow_within mix)
open LinkShared.Run (files)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def layout : Layout := ⟨.x86,false,false,none,none,false,false,false,[false,false],none,false⟩

theorem ordinary : Ordinary j1 layout where
  fixed := by kernel_rfl
  finalImage := by kernel_rfl
  output := by kernel_rfl
  recovery := by intro h; cases h
  defaultBranch := rfl
  level := .inl rfl
  optimize := rfl
  unpacked := rfl
  got := by decide
  disjoint := rfl
  report := rfl

theorem positive : MeantFor .gnu files args := .inl ⟨_,asks⟩

/-- A switch that is off is insufficient. Flips alone take the same
optimizer exit. An overlap instead fails on a retained word. -/
theorem controls :
    next {layout with optimizeBB := true} = .leave .retry ∧
    next {layout with noInhibit := true} = .leave .discarded ∧
    next {layout with lld := true, optLevel := some 2} = .leave .branch ∧
    finalChecks layout [1] = .leave .branch ∧
    next {layout with overlap := some "overlap"} = .foreign ∧
    ∃ w ∈ compute .nothing .foreign, w ∈ table (.compute .nothing) ∧
      Event.foreign ∈ w.events ∧ w ∉ compute .nothing .settled := by
  decide

def clean (f : Fn) : List Path := (table f).filter fun w => !w.events.contains .foreign

theorem accounted (p : Prop) : Accounts p clean := by
  intro f w h
  simp [clean] at h
  exact ⟨h.1,fun _ => h.2⟩

theorem schedule : Returns (route clean (next layout)) .link true passes :=
  ⟨40,follow_within (pick := pick) (by decide +kernel)⟩

def types : Between := ⟨Unit,List String,ByteArray,ByteArray,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def stages : Calls types.types where
  openInputs _ := fun (xs : List String) => if xs = args then some ((),["a.o","b.o"]) else none
  select fs _ paths := paths.mapM fs.read
  parse b := if SystemLink.isElf b then some b else none
  comdat _ _ := some ()
  globals _ _ := some ()
  edges _ _ := some ()
  winners _ _ _ _ := ()
  bind _ _ _ _ := some ()
  overlaps _ _ _ := false
  markEarly _ _ _ _ _ := ()
  drain _ _ := ()
  finishMarks _ _ _ _ _ := some fun _ _ => true
  collect _ _ _ _ _ := some fun _ _ => true
  collects _ := false
  kept _ _ _ := true
  classify _ _ _ := some ()
  undefined _ _ _ _ := some ()
  bin _ _ _ _ := some ()
  references _ _ _ _ := some ()
  scan x _ _ _ _ _ := some x
  place _ _ _ _ _ := some ()
  shape _ _ _ _ _ _ := some ()
  frames _ _ _ _ _ := some ()
  assign _ _ _ _ _ := some ()
  first := ()
  next _ _ _ _ _ := none
  count _ := 0
  sizes _ := []
  sections _ := ()
  extent _ _ _ _ _ := some 0
  contents _ _ _ _ _ := some ⟨[],[]⟩
  dynamic _ _ _ _ _ := some []
  unwind _ _ _ _ _ := some []
  tables _ _ _ _ _ := some []
  headers _ _ _ _ _ := some []
  identify _ b := some b

theorem executes : ∃ s, replay stages mix files args passes (start stages) = some s ∧
    s.objects = some [LinkShared.first,LinkShared.second] ∧ s.out = some ByteArray.empty := ⟨_,rfl,rfl,rfl⟩

def here (fs : Files) (xs : List String) := fs = files ∧ xs = args

theorem witness : DrivesFor stages .gnu mix here (fun _ _ => some ByteArray.empty) := by
  apply drivesFor
  rintro _ _ ⟨rfl,rfl⟩ _ j o hand cover
  have eq : j = j1 := by
    obtain ⟨_,_,one,_,_,_,_⟩ := hand
    exact (congrArg Command.State.job (Except.ok.inj (one.symm.trans interprets))).trans job_
  subst j
  obtain ⟨s,run,_,out⟩ := executes
  simp only [SystemLink.Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at cover
  exact ⟨layout,clean,true,passes,s,cover.1.symm,ordinary,accounted _,schedule,run,out.symm⟩

#print axioms positive
#print axioms controls
#print axioms schedule
#print axioms witness
end LinkReference.Equivalence.DriverRouteEvidence.Witness
