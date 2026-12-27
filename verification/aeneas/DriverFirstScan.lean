import DriverScanFlagSeedLive
import DriverScanJoinProvider

/-! The GNU first job supplies both the per-file range and the ordered
byte borrow used by the strong-provider proof. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverFirstScan
open DriverScanFlagSeed DriverScanSeeds DriverProductionSlots DriverGlobalFlagsExtract
open DriverScanJoinFile bald_layout_placement Scan.Static Scan.Loop
open bald_reloc_scan_x86_64.bald_reloc_scan_loop
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [bald_reloc_scan_x86_64.Foreign σ]
  {s : Walk ρ} {p q : Inputs σ} {program : BaldStage.Program σ}
  {stage : BaldStage.Sections}
  [bald_reloc_scan_x86_64.Calls σ] {access : DriverScanTargets.Access σ}

/-- Every index comes from the same successful serial walk. -/
def Ordered (s : Walk ρ) (q : Inputs σ) : Prop :=
  q.common.global_flags.val.length = s.r.globals.val.length ∧
  ∀ n g, s.r.globals.val[n]? = some g →
    SafeSlot n ∧ ∃ (id : bald_reloc.bald_input_types.GlobalId), ∃ f, id.val = n ∧
      bald_reloc.global_flags_of (s.call.policy s.files s.r) (id,g) false = ok f ∧
      q.common.global_flags.val[n]? = some f

/-- Identify the flags by the actual global ID of the relocation. -/
def AtPC (s : Walk ρ) (q : Inputs σ) (r : bald_elf_abi.Rela) : Prop :=
  ∃ id g byte, globalAt (context q) (row r).symbol = some id ∧
    s.r.globals.val[id.val]? = some g ∧ SafeSlot id.val ∧
    bald_reloc.global_flags_of (s.call.policy s.files s.r) (id,g) false = ok byte ∧
    (context q).global_flags.val[id.val]? = some byte ∧
    byte &&& 1#u8 = 0#u8 ∧ byte &&& 16#u8 = 0#u8

omit [bald_reloc_scan_x86_64.Calls σ] in
theorem position (order : Ordered s q) {r : bald_elf_abi.Rela}
    (id : bald_input_types.GlobalId) (f : Std.U8)
    (atId : globalAt (context q) (row r).symbol = some id)
    (atF : (context q).global_flags.val[id.val]? = some f)
    (low : f &&& 1#u8 = 0#u8) (off : f &&& 16#u8 = 0#u8) : AtPC s q r := by
  have lt : id.val < s.r.globals.val.length := by
    rw [← order.1]
    exact (List.getElem?_eq_some_iff.mp atF).1
  have atG := List.getElem?_eq_getElem lt
  obtain ⟨safe,i,b,h,run,get⟩ := order.2 _ _ atG
  cases (show id = i from UScalar.eq_of_val_eq h.symm)
  cases Option.some.inj (atF.symm.trans get)
  exact ⟨_,_,_,atId,atG,safe,run,atF,low,off⟩

omit [bald_reloc_scan_x86_64.Calls σ] in
theorem atPC (order : Ordered s q) {r : bald_elf_abi.Rela}
    (use : DriverScanDirect.Use (context q) r) : AtPC s q r := by
  obtain ⟨id,f,atId,atF,low,off⟩ := use.flags
  exact position order id f atId atF low off

theorem tables (facts : JobFacts s program.binding p)
    (targets : DriverScanTargets.Tables access program stage p)
    (success : first s p = ok q) :
    DriverScanTargets.Tables access program stage q ∧
    DriverScanUses.Tables s.files s.r program.files program.binding q := by
  obtain ⟨_,_,rfl,_,_,_,_,_,_,_,reached,_⟩ := first_success facts success
  refine ⟨⟨targets.files,targets.size,targets.targets,targets.flags⟩,
    reached,targets.files.symm,facts.object,?_,?_,?_⟩
  · rw [← facts.ids,facts.maps]; rfl
  · have own := facts.globals
    rw [facts.maps] at own
    exact own
  · have infos := congrArg (List.map (fun v => v.2.2.2.2.map (·.st_info))) facts.files
    rw [targets.files] at infos
    simp only [List.map_map,Function.comp_def] at infos
    exact infos


/-- Execute the prepared range, retaining the outer Result even when
the builder fails before the first placement borrow. -/
def launch (s : Walk ρ) (p : Inputs σ) := do
  let q ← first s p
  let range ← ScanTargets.indices q.places
  scanRange q range

theorem failed (p : Inputs σ) {e} (bad : s.run s.call = fail e) :
    launch s p = fail e := by
  rw [launch,first_error e bad]; simp

theorem diverged (p : Inputs σ) (bad : s.run s.call = div) :
    launch s p = div := by
  rw [launch,first_div bad]; simp

def Started (s : Walk ρ) (p q : Inputs σ) (x : X86 (σ := σ)) : Prop :=
  first s p = ok q ∧ q.file = p.file ∧ q.obj = p.obj ∧ q.globals = p.globals ∧
  q.places = p.places ∧ s.run s.call = ok q.common.global_flags.val ∧ Ordered s q ∧
  (∀ build : DriverScanPrepareExtract.Call → Slice Std.U8, build s.call = q.common.global_flags →
    ∀ diagnostics noinhibit messagesEmpty, viaWarnings s p build diagnostics noinhibit messagesEmpty =
      some (false,[false,false,false,p.options.no_reloc_overflow,absolute q],false)) ∧
  Whole q x ∧ seed x = ok fresh ∧ fresh.got.val = [] ∧ fresh.imports.val = [] ∧
  launch s p = ok (.Ok (),x,fresh)

theorem started (facts : JobFacts s program.binding p)
    (success : first s p = ok q) {x : X86 (σ := σ)} (whole : Whole q x) :
    Started s p q x := by
  obtain ⟨v,_,eq,borrow,run,len,_,_,_,_,_,each,warnings,_,dispatch_,y,init,_,seeded,got,imports⟩ :=
    first_success facts success
  have ⟨_,_,indices,begin_,_,scan⟩ := whole
  cases ok.injEq.mp (begin_.symm.trans init)
  refine ⟨success,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,
    run,⟨len,each⟩,?_,whole,seeded,got,imports,?_⟩
  · intro build same d n m
    rw [borrow] at same
    exact (warnings build same d n m).trans dispatch_
  · simp [launch,success,indices,scanRange,begin_,seeded,scan]

#print axioms atPC
#print axioms tables
#print axioms failed
#print axioms diverged
#print axioms started
end LinkReference.Equivalence.DriverFirstScan
