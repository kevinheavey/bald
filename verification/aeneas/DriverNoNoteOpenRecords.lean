import DriverNoNoteOpen
import DriverDeliveredHeadersReplay

/-! The record contract at this prefix can be supplied by a single
Direct trace. The size and Ready hypotheses rule out a vacuous
universal over impossible calls. -/
namespace DriverNoNoteOpen
open Aeneas Aeneas.Std LinkRoutes DriverWriters DriverCommittedField
open DriverDeliveredHeaders DriverStaticRows DriverHeaderTail HeaderStage
open LinkReference.Equivalence

variable {ν : Type} [bald_output_notes.Foreign ν]
  {par : Par} {w : Work} {sym ts hs : Stores}
  {s : BaldStage.Sections} {a : BaldStage.Addresses} {x : BaldStage.Settings}
  {n : Nat} {i : Between} {c : Calls i.types} {z : LinkRoutes.Program i.types}
  {l : i.Sections × i.Addresses} {one : Content} {frames : Stores}

theorem records_iff (calls : DriverCommittedField.Static (i := i) c z l n one frames ts hs)
    (h : Joined x s w n) (ready : HeaderClaims.Ready Bound x w s a n)
    (sites : LayoutStage.Sited s.outputs a)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1)
    {u : Slice Std.U8} (size : u.val.length = n) :
    Records (i := i) ν Bound par w sym (BaldStage.bytesOf u) c z l ↔
      one.notes = [] ∧ @Projected ν Direct _ direct par w u sym [] ts hs := by
  constructor
  · intro recorded
    obtain ⟨tables,headers,_,trace,raw,_⟩ := produce h ν par ready sites size later
    have match_ := recorded u rfl _ _ _ trace
    simp only [calls.contents,calls.symbols,calls.front,Option.map_some,Option.some.injEq] at match_
    exact ⟨match_.1,by rwa [match_.2.1,match_.2.2]⟩
  · rintro ⟨empty,raw⟩ v eq notes tables headers other
    have same := sameBytes eq
    subst v
    have trace := (h.projected ν par u sym [] ts hs).mpr ⟨rfl,raw⟩
    obtain ⟨e,t,f⟩ := unique trace other
    rw [calls.contents,calls.symbols,calls.front,Option.map_some,empty,e,t,f]
    exact ⟨rfl,rfl,rfl⟩

#print axioms records_iff
end DriverNoNoteOpen
