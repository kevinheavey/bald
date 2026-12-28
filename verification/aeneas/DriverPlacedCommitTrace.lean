import DriverPlacedCommitBounds
import DriverPlacedCommitRow
import DriverDeliveredHeadersControls

/-! The input thread is described by the returned share and its remaining
stores. Header calls are identified only at the intermediate bytes. -/
open Aeneas Aeneas.Std LinkRoutes HeaderStage
open DriverPlacedWord DriverAppliedWord DriverProductionPublish
open DriverDeliveredHeaders DriverCommittedField
namespace DriverPlacedCommit

variable {i : BaldStage.Inner} {α : Type} [SharedTypes.Foreign α]
  {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
  {δ β σ L : Type} [bald_output_header_layout.Foreign δ]
  [bald_output_content_validate.Foreign β] [bald_output_apply_x86_64_section.Foreign σ]
  [bald_output_apply_x86_64_section.ForeignCalls σ]
  {header : HeaderHandover.Layout (σ := δ)} {seed initial still protect}
  {s : BaldStage.Sections} {a : BaldStage.Addresses} {t : Host} {site : CopySite β}
  {n : Nat} {w : Work} {u : Slice Std.U8} {rest sym : Stores} {par : Par}
  {c : Calls (i.types α)} {x : BaldStage.Program α}

structure CallsAt (ν τ : Type) [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
    (par : Par) (w : Work) (sym : Stores) (c : Calls (i.types α)) (x : BaldStage.Program α)
    (s : BaldStage.Sections) (a : BaldStage.Addresses) (n : Nat)
    (t : Host) (u : Slice Std.U8) (rest : Stores) : Prop where
  size : Stage.extent c (x.inner (i := i)) s a = some n
  inputs : (c.contents x.settings x.files x.binding s a).map Content.inputs =
    some (content t u rest).inputs
  dynamic : c.dynamic x.settings x.files x.binding s a = some []
  unwind : c.unwind x.settings x.files x.binding s a = some []
  records : Records (i := between i α) ν τ par w sym (intermediate n (content t u rest) [])
    c (x.inner (i := i)) (s,a)

open bald_output_apply_x86_64_section

theorem trace {look : Lookups L} {l : L} {S : Section (σ := σ)} {v : Std.U64}
    (frame : Frame header seed initial still protect s a t site)
    (h : Emitted a t site look l S v u) (other : Remaining a t rest)
    (g : NoteBytes.Grows ν) (ready : HeaderClaims.Ready τ x.settings w s a n)
    (none_ : s.note = none) (empty : s.metadata = [])
    (symbols : ∀ y ∈ sym, w.base.val ≤ y.1 ∧ y.1 < n)
    (calls : CallsAt (i := i) ν τ par w sym c x s a n t u rest) :
    a.finish ≤ n ∧ (∀ z ∈ rest, z.1 < t.offset.val ∨ t.offset.val + 8 ≤ z.1) ∧
    ∃ ts hs, Static (i := between i α) c (x.inner (i := i)) (s,a) n (content t u rest) [] ts hs ∧
      Apart (stages (content t u rest) [] ts hs) ∧
      DriverFreshZeros.Bounded n (stages (content t u rest) [] ts hs) := by
  have len : (intermediate n (content t u rest) []).size = n := by
    rw [intermediate,DriverExtent.write_size,DriverExtent.write_size]; exact Array.size_replicate
  obtain ⟨old,eq,size⟩ := HeaderClaims.slice_of _ (len.symm ▸ ready.mapped)
  obtain ⟨ns,ts,hs,pr,_⟩ := produce par g ready (placement frame).1 (size.trans len)
    (fun y m => (symbols y m).1)
  obtain ⟨rfl,r⟩ := ranges g ready none_ empty symbols (size.trans len) pr
  obtain ⟨notes,tables,front⟩ := calls.records old eq _ _ _ pr
  have whole : c.contents x.settings x.files x.binding s a = some (content t u rest) := by
    have inp := calls.inputs
    change (c.contents x.settings x.files x.binding s a).map Content.notes = some [] at notes
    cases e : c.contents x.settings x.files x.binding s a with
    | none => simp [e] at inp
    | some z =>
      cases z
      simp only [e,Option.map_some,Option.some.injEq] at inp notes
      rw [inp,notes]; rfl
  have room := ready.given.sorted.2.1.trans ready.given.sorted.2.2
  obtain ⟨bound,away⟩ := zones frame h other
  have head := frame.headers.2.trans (Nat.le_trans (Nat.le_add_right _ _) frame.location.text.file)
  exact ⟨room,away,ts,hs,⟨calls.size,whole,calls.dynamic,calls.unwind,tables,front⟩,
    r.permissions head room bound⟩

#print axioms trace
end DriverPlacedCommit
