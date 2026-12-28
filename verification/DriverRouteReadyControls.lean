import DriverRouteReady
import DriverRouteFreshCases
import DriverLastHintExamples
import DriverNoSlotPCExamples

/-! Keep the live PC32 pair as bytes past parse. The slot token records
the hint and the placement counts unwind rows. This model checks ELF
magic only and emits an empty buffer. -/
namespace LinkReference.Equivalence.DriverRouteReady.Controls
open LinkRoutes LinkSchedule DriverRouteFresh DriverRouteEvidence
open DriverFreshExits (argv)
open DriverFreshExits.Cases (cold)
open DriverPositiveExample.PC (files program first)
open DriverWitness (passes mix)
open DriverLastHint.Examples (setting report base)
open DriverRouteFresh.Cases (checks fresh)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

abbrev types : Between :=
  { DriverLastHint.Examples.types with Raw := ByteArray, Object := ByteArray }

def model (rows : Nat) : Calls types.types where
  openInputs _ (xs : List String) := if xs = argv then some (setting,()) else none
  select fs _ _ := ["a.o","b.o"].mapM fs.read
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
  references _ _ _ h := some h
  scan _ _ _ _ refs _ := some refs
  place _ _ _ _ h := some (Nat.mul 8 h)
  shape _ _ _ bytes _ _ := some bytes
  frames _ _ _ bytes _ := some bytes
  assign _ _ _ bytes _ := some (Nat.add base bytes)
  first := (1 : Nat)
  next q _ _ _ addr := DriverLastHint.retry q (report rows addr) id (some (0 : Nat))
  count := id
  sizes n := [n]
  sections := id
  extent _ _ _ _ _ := some 0
  contents _ _ _ _ _ := some ⟨[],[]⟩
  dynamic _ _ _ _ _ := some []
  unwind _ _ _ _ _ := some []
  tables _ _ _ _ _ := some []
  headers _ _ _ _ _ := some []
  identify _ b := some b

def input : LinkRoutes.Program types.types := ⟨setting,[first,LinkShared.second],(),fun _ _ => true⟩

theorem selected : Stage.inputs (model 1) files argv = some input := by kernel_rfl

def policy (p : LinkRoutes.Program types.types) (hp : Stage.inputs (model 1) files argv = some p) :
    DriverLastHint.Policy (model 1) p := by
  cases Option.some.inj (hp.symm.trans selected)
  exact ⟨setting,report 1,fun _ => id,fun _ => some (0 : Nat),fun _ => rfl⟩

theorem fits (p hp a) (h : Stage.addresses (model 1) p (model 1).first = some a) :
    DriverLastHint.Ordinary (policy p hp).setting ((policy p hp).report a) := by
  cases Option.some.inj (hp.symm.trans selected)
  have ha : some (base + 8) = some a := h
  cases ha
  exact DriverLastHint.Examples.ordinary

theorem faithful : Faithful (model 1) files argv where
  overlap := by intro x xs raw us d s e b _ _ _ _ _ _ h; cases h
  apart := by
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    simp [LinkRoutes.Apart]

def play (c : Calls types.types) := replay c mix files argv passes (start c)

noncomputable def meaning : Meanings (LinkRoutes.Program types.types) Nat (Nat × Nat) where
  invocation := DriverFreshExits.driver
  on fs args := fs = files ∧ args = argv
  knows p sel kept := p.files = sel.link.source.files.toList.map (·.bytes) ∧
    sel = program.grown [] ∧ kept = fun _ => true
  slots _ := {}
  changes _ _ _ := false
  places _ _ := DriverPositiveExample.PC.places

theorem linked : Linked meaning files argv program :=
  ⟨⟨rfl,rfl⟩,DriverPositiveExample.PC.bfd.1,by
    change (referenceFor (.driver "ld.bfd") files Witness.args).isSome
    rw [DriverPositiveExample.PC.bfd.2.1]; rfl⟩

theorem choose (p) (hp : (driven (model 1)).select files argv = some p) :
    ∃ extra kept, Chose meaning files argv program extra kept p := by
  cases Option.some.inj (hp.symm.trans selected)
  refine ⟨[],fun _ => true,linked,by kernel_rfl,?_,rfl,rfl⟩
  change input.files = program.link.source.files.toList.map (·.bytes)
  rw [DriverPositiveExample.PC.selected,DriverPositiveExample.PC.one_is,LinkShared.Run.two_is]
  rfl

theorem success :
    ∃ s extra kept, play (model 1) = some s ∧ s.out = some ByteArray.empty ∧
      retained s = some input ∧ s.slots = some (1 : Nat) ∧
      s.frames = some (8 : Nat) ∧ s.addresses = some (base+8) ∧
      LinkReference.Equivalence.Ready (driven (model 1)) meaning files argv program extra
        kept input 1 (8,base+8) := by
  have actual : ∃ s, play (model 1) = some s ∧ Materialized (i := types) files id s ∧
      s.out = some ByteArray.empty := by
    have result : (play (model 1)).map (fun s => (s.objects,s.out)) =
        some (some [first,LinkShared.second],some ByteArray.empty) := by kernel_rfl
    obtain ⟨s,run,eq⟩ := Option.map_eq_some_iff.mp result
    obtain ⟨_,_,objects,_⟩ := DriverRouteFresh.Cases.materialized
    exact ⟨s,run,⟨⟨first,LinkShared.second,(Prod.mk.inj eq).1,rfl,rfl⟩,objects.target⟩,
      (Prod.mk.inj eq).2⟩
  obtain ⟨s,run,objects,out⟩ := actual
  obtain @⟨j,_,_,_,_,hand,_,_,cover,_⟩ := DriverPositiveExample.PC.bfd.1
  have extracted : DirectOrder checks.extracted := by unfold DirectOrder; decide
  have visits : DirectOrder checks.visits := by unfold DirectOrder; decide
  have got : ∀ b ∈ checks.scans, b = false := by decide
  have obs : DriverRouteFresh.observed files j program cold .caller checks (machines id s) passes := by
    unfold DriverRouteFresh.observed
    rw [DriverFreshExits.proceeds (DriverFreshExits.ordinary_guards fresh hand),
      safe hand objects extracted visits]
    rw [settled (inv := DriverFreshExits.driver) (files := files) (args := argv)
      ⟨hand,program.options,cover,rfl⟩ (ordinary hand cover got)]
    obtain ⟨_,schedule,_⟩ := DriverRouteFresh.Cases.positive.2.2.2
    exact schedule
  have enough : ∀ extra kept p t, Chose meaning files argv program extra kept p →
      (driven (model 1)).scan p = some t →
      (meaning.slots t).Enough (program.grown extra) (meaning.changes p) kept := by
    intro extra kept p t chosen _
    rw [chosen.knows.2.1,chosen.knows.2.2]
    exact DriverNoSlotPC.Examples.accepted.2.2.2.2
  obtain ⟨_,_,_,_,output,p,t,f,a,extra,kept,same,hp,h,r⟩ :=
    DriverRouteReady.ready rfl linked hand fresh objects extracted visits got obs run out faithful
      DriverWitness.together.2.2.1 policy fits choose enough
  cases Option.some.inj (hp.symm.trans selected)
  cases Option.some.inj (h.firstSlots.symm.trans (show LinkRoutes.Stage.slots (model 1) input
    (model 1).first = some (1 : Nat) from rfl))
  cases Option.some.inj (h.firstFrames.symm.trans (show Stage.frames (model 1) input
    (model 1).first = some (8 : Nat) from rfl))
  cases Option.some.inj (h.firstAddresses.symm.trans (show Stage.addresses (model 1) input
    (model 1).first = some (base+8) from rfl))
  exact ⟨s,extra,kept,run,output,same,h.slots,h.frames,h.addresses,r⟩

/-- A changed recount breaks this trace. The successful run cannot
justify slots or placement from a second round. -/
theorem rejected :
    play (model 2) = none ∧ (driven (model 1)).scan input ≠ some 2 ∧
    (driven (model 1)).place input 1 ≠ some (16,base+16) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,r⟩ := success
  rw [r.scanned,r.placed]
  exact ⟨by kernel_rfl,by decide,by decide⟩

/-- Reversing just the two reads preserves success and the address,
but loses the ordered bytes required by the fresh execution. -/
def swapped : Calls types.types :=
  { model 1 with select := fun fs _ _ => ["b.o","a.o"].mapM fs.read }

theorem wrong_order :
    ∃ s, play swapped = some s ∧ s.out = some ByteArray.empty ∧
      s.addresses = some (base+8) ∧ ¬ Materialized (i := types) files id s := by
  have result : (play swapped).map (fun s => (s.out,s.addresses,s.objects)) =
      some (some ByteArray.empty,some (base+8),some [LinkShared.second,first]) := by kernel_rfl
  obtain ⟨s,played,eq⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨out,rest⟩ := Prod.mk.inj eq
  obtain ⟨addr,objs⟩ := Prod.mk.inj rest
  refine ⟨s,played,out,addr,?_⟩
  intro h
  obtain ⟨a,b,eq,left,_⟩ := h.files
  rw [objs] at eq
  cases eq
  have mismatch : first ≠ LinkShared.second := by
    intro same
    have left : first.size = 760 := by kernel_rfl
    have right : LinkShared.second.size = 536 := by kernel_rfl
    exact absurd (left.symm.trans ((congrArg ByteArray.size same).trans right)) (by decide)
  exact mismatch (Option.some.inj left)

#print axioms wrong_order
#print axioms choose
#print axioms success
#print axioms rejected
end LinkReference.Equivalence.DriverRouteReady.Controls
