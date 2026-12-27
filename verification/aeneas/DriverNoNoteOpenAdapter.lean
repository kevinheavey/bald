import DriverHeaderTailRows

/-! The only OutputNotes foreign function is add_property. On this path
the translated notes call returns the empty vector before invoking it.
Use a length witness for the existing global interface, then transport
the calls, intermediate slices and stores back to any implementation. -/
namespace DriverNoNoteOpen
open Aeneas Aeneas.Std Result DriverHeaderTail DriverDeliveredHeaders
open LinkRoutes DriverWriters HeaderStage DriverStaticRows

/-- A witness to the width contract only. No property bytes from this
function occur in the transferred execution. -/
inductive Width | witness

private def extend (v : alloc.vec.Vec Std.U8) (p : NoteBytes.Property) :
    Result (alloc.vec.Vec Std.U8) :=
  if h : v.val.length + NoteBytes.wide p ≤ Std.Usize.max then
    ok ⟨.from (v.val ++ List.replicate (NoteBytes.wide p) 0#u8) (by simpa using h)⟩
  else fail .panic

scoped instance width : bald_output_notes.Foreign Width where
  function0 v p _ _ := extend v p

theorem grows : NoteBytes.Grows Width := by
  intro v p h
  change ∃ u, extend v p = ok u ∧ _
  unfold extend
  rw [dite_eq_left h]
  exact ⟨_,rfl,by simp [alloc.vec.Vec.val]⟩

variable {x : BaldStage.Settings} {s : BaldStage.Sections} {a : BaldStage.Addresses}
  {w : Work} {n : Nat} {par : Par} {old new : Slice Std.U8} {sym ns ts hs : Stores}
  (h : Joined x s w n)
include h

theorem widthCall : bald_output_notes.notes (σ := Width) w.notes w.own =
    ok (alloc.vec.Vec.new NoteBytes.Piece) := h.empty Width

theorem widthRun (par : Par) (ready : HeaderClaims.Ready Bound x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (size : old.val.length = n)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1) :
    ∃ tables headers v,
      @Projected Width Bound width _ par w old sym [] tables headers ∧
      @Made Width Bound width _ par w old v ∧
      BaldStage.bytesOf v = write (write (BaldStage.bytesOf old) tables) headers := by
  obtain ⟨notes,tables,headers,trace,v,run,eq⟩ :=
    DriverDeliveredHeaders.produce par grows ready sites size later
  obtain rfl := ((h.projected Width par old sym notes tables headers).mp trace).1
  exact ⟨tables,headers,v,trace,run,eq⟩

variable (ν : Type) [bald_output_notes.Foreign ν]

theorem sameCall :
    @bald_output_notes.notes Width width w.notes w.own =
      bald_output_notes.notes (σ := ν) w.notes w.own :=
  (widthCall h).trans (h.empty ν).symm

theorem made :
    @Made Width Bound width _ par w old new ↔ Made ν Bound par w old new := by
  simp only [Made,sameCall h ν]

theorem projected :
    @Projected Width Bound width _ par w old sym ns ts hs ↔
      Projected ν Bound par w old sym ns ts hs := by
  simp only [Projected,sameCall h ν]

theorem directTrace :
    @Projected Width Bound width _ par w old sym ns ts hs ↔
      ns = [] ∧ @Projected ν Direct _ direct par w old sym ns ts hs :=
  (projected h ν).trans (h.projected ν par old sym ns ts hs)

/-- Produce on the actual slices. Both raw section callees and the
adapter return the same trace here. The symbol edits remain arbitrary
above the split, including the empty list. -/
theorem produce (par : Par) (ready : HeaderClaims.Ready Bound x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (size : old.val.length = n)
    (later : ∀ y ∈ sym, w.base.val ≤ y.1) :
    ∃ tables headers v,
      Projected ν Bound par w old sym [] tables headers ∧
      @Projected ν Direct _ direct par w old sym [] tables headers ∧
      Made ν Bound par w old v ∧ @Made ν Direct _ direct par w old v ∧
      BaldStage.bytesOf v = write (write (BaldStage.bytesOf old) tables) headers := by
  obtain ⟨tables,headers,v,trace,run,eq⟩ := widthRun h par ready sites size later
  have raw := ((directTrace h ν).mp trace).2
  have actual := (made h ν).mp run
  exact ⟨tables,headers,v,(projected h ν).mp trace,raw,actual,
    (DriverStaticRows.made h.static h.shaped ν par old v).mp actual,eq⟩

#print axioms grows
#print axioms widthCall
#print axioms widthRun
#print axioms sameCall
#print axioms made
#print axioms projected
#print axioms directTrace
#print axioms produce
end DriverNoNoteOpen
