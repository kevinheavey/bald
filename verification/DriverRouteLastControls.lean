import DriverRouteLast
import DriverLastHintExamples
import DriverRouteEvidenceWitness
import DriverGnuDomainPositive
import DriverNoSlotPCExamples

/-! Replay the static schedule on the raw ld.bfd PC32 pair. The slot
token distinguishes rounds even though the live relocation needs no GOT
or PLT. Objects become unit tokens after the ELF magic check. Addresses
come from the recount model and writers are empty. The check ends at Ready. -/
namespace LinkReference.Equivalence.DriverRouteLast.Controls
open LinkRoutes DriverRouteEvidence
open DriverWitness (mix passes)
open DriverLastHint.Examples (types setting calls report base)
open Witness (args j1)
open DriverPositiveExample.PC (files program)
open DriverGnuDomain (inv Domain)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def model (rows : Nat) : Calls types.types :=
  { calls rows with
    openInputs := fun _ (xs : List String) => if xs = args then some (setting,()) else none
    select := fun fs _ _ => do
      guard (SystemLink.isElf (← fs.read "a.o"))
      guard (SystemLink.isElf (← fs.read "b.o"))
      return [(),()]
    extent := fun _ _ _ _ _ => some 0
    contents := fun _ _ _ _ _ => some ⟨[],[]⟩
    dynamic := fun _ _ _ _ _ => some []
    unwind := fun _ _ _ _ _ => some []
    tables := fun _ _ _ _ _ => some []
    headers := fun _ _ _ _ _ => some [] }

def input : LinkRoutes.Program types.types := ⟨setting,[(),()],(),fun _ _ => true⟩

theorem selected : Stage.inputs (model 1) files args = some input := by kernel_rfl

def policy (p : LinkRoutes.Program types.types) (hp : Stage.inputs (model 1) files args = some p) :
    DriverLastHint.Policy (model 1) p := by
  cases Option.some.inj (hp.symm.trans selected)
  exact ⟨setting,report 1,fun _ => id,fun _ => some (0 : Nat),fun _ => rfl⟩

theorem ordinary (p hp a) (h : Stage.addresses (model 1) p (model 1).first = some a) :
    DriverLastHint.Ordinary (policy p hp).setting ((policy p hp).report a) := by
  cases Option.some.inj (hp.symm.trans selected)
  have ha : some (base + 8) = some a := h
  cases ha
  exact DriverLastHint.Examples.ordinary

theorem faithful : Faithful (model 1) files args where
  overlap := by intro x xs raw us d s e b _ _ _ _ _ _ h; cases h
  apart := by
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    simp [LinkRoutes.Apart]

def play (c : Calls types.types) := replay c mix files args passes (start c)

/-- Changing only the recount makes the settle event impossible.
Failing the undefined check, scan or assignment also breaks this very
same success schedule, even with all writers still available. -/
theorem rejected :
    play (model 2) = none ∧
    play {model 1 with undefined := fun _ _ _ _ => none} = none ∧
    play {model 1 with scan := fun _ _ _ _ _ _ => none} = none ∧
    play {model 1 with assign := fun _ _ _ _ _ => none} = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> kernel_rfl

theorem observed : ∃ s, play (model 1) = some s ∧ s.slots = some (1 : Nat) ∧
    s.frames = some (8 : Nat) ∧ s.addresses = some (base+8) := by
  refine ⟨(play (model 1)).getD (start (model 1)),?_,?_,?_,?_⟩ <;> kernel_rfl

noncomputable def meaning : Meanings (LinkRoutes.Program types.types) Nat (Nat × Nat) where
  invocation := inv
  on := Domain
  knows p sel kept := p = input ∧ sel = program.grown [] ∧ kept = fun _ => true
  slots _ := {}
  changes _ _ _ := false
  places _ _ := DriverPositiveExample.PC.places

theorem chose : Chose meaning files args program [] (fun _ => true) input :=
  ⟨⟨DriverGnuDomain.positive.1,DriverGnuDomain.positive.2.1,by
    change (referenceFor inv files args).isSome
    rw [DriverGnuDomain.positive.2.2.1]; rfl⟩,rfl,rfl,rfl,rfl⟩

theorem enough : (meaning.slots 1).Enough (program.grown []) (meaning.changes input)
    (fun _ => true) := DriverNoSlotPC.Examples.accepted.2.2.2.2

theorem facts : CommandFacts inv files args j1 Witness.layout := by
  obtain ⟨hands,_,_,covers,_⟩ := DriverGnuDomain.positive.2.1
  refine ⟨?_,program.options,covers,by
    simp only [SystemLink.Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at covers
    exact covers.1.symm⟩
  have parse : (inv.interpret args : CoreLink.Snapshot _).run files = .ok Witness.stateOf :=
    by kernel_rfl
  obtain ⟨words,plugged,read,given,icf,matched,takes⟩ := hands
  cases Except.ok.inj (read.symm.trans parse)
  rw [← Witness.job_]
  exact .intro words plugged read given icf matched takes

theorem success :
    ∃ s, play (model 1) = some s ∧ Exact (model 1) s input 1 8 (base+8) ∧
      LinkReference.Equivalence.Ready (driven (model 1)) meaning files args program []
        (fun _ => true) input 1 (8,base+8) := by
  obtain ⟨s,played,st,sf,sa⟩ := observed
  obtain ⟨_,p,t,f,a,hp,h⟩ := recovered facts Witness.ordinary (Witness.accounted _)
    Witness.schedule played faithful DriverWitness.together.2.2.1 policy ordinary
  cases Option.some.inj (hp.symm.trans selected)
  cases Option.some.inj (h.slots.symm.trans st)
  cases Option.some.inj (h.frames.symm.trans sf)
  cases Option.some.inj (h.addresses.symm.trans sa)
  exact ⟨s,played,h,h.ready chose enough⟩

/-- The second round's results cannot be substituted on this replay. -/
theorem stale :
    (driven (model 1)).scan input ≠ some 2 ∧
    (driven (model 1)).place input 1 ≠ some (16,base+16) := by
  obtain ⟨_,_,_,ready⟩ := success
  rw [ready.scanned,ready.placed]
  decide

#print axioms rejected
#print axioms observed
#print axioms success
#print axioms stale
end LinkReference.Equivalence.DriverRouteLast.Controls
