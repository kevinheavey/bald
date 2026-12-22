import LinkPatchMixed
import LinkPatchQueue

/-! Order-independent validation of a forecast containing both kinds
of operation. The two loops of commit observe one operation per
non-skipped section. Dirty intervals keep the actual enumeration. -/
namespace LinkPatch.Mixed
open Relr Relr.Store Relr.Elf Partition

variable {old : ByteArray} {before now : List ByteArray} {hashed : Bool}
  {p : Predict.Prediction} {ops : List Operation}

abbrev forecast (old : ByteArray) (p : Predict.Prediction) := program (bytes old) p.edits

theorem count (made : Predict.predict old before now hashed = .ok p) :
    (forecast old p).length ≤ old.size := by
  simpa [forecast,sections] using
    (show (sections (program (bytes old) p.edits)).length ≤ old.size from Launch.bound made (sublist (bytes old) p.edits))

private theorem enough {ops : List Operation} (old : File) {bs : List Selection.Body}
    (fromInput : ∀ op ∈ ops, op ∈ program old bs) : (dirty ops).length ≤ 10 * ops.length := by
  induction ops with
  | nil => simp [dirty]
  | cons op ops ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp fromInput
    have tail := ih rest
    have limit : (op.gaps.getD []).length ≤ 8 := by
      cases hg : op.gaps with
      | none => decide
      | some xs => exact (bounded op first _ hg).2.1
    simp only [dirty,List.flatMap_cons,Operation.dirty,List.length_append,List.length_map,
      List.length_cons,List.length_nil] at tail ⊢
    omega

theorem capacity (made : Predict.predict old before now hashed = .ok p)
    (perm : ops.Perm (forecast old p)) :
    ops.length ≤ old.size ∧ (dirty ops).length ≤ 10 * old.size := by
  have n : ops.length ≤ old.size := by rw [perm.length_eq]; exact count made
  exact ⟨n,Nat.le_trans (enough (bytes old) (bs := p.edits) (fun _ h => perm.mem_iff.mp h))
    (Nat.mul_le_mul_left _ n)⟩

theorem uniform (perm : ops.Perm (forecast old p)) :
    pureWindows ops = Launch.onlyWindows (bytes old) p.edits := by
  rw [← pure]
  apply Bool.eq_iff_iff.mpr
  simp only [pureWindows,List.all_eq_true]
  exact ⟨fun h x mem => h x (perm.mem_iff.mpr mem),fun h x mem => h x (perm.mem_iff.mp mem)⟩

theorem scheduled (made : Predict.predict old before now hashed = .ok p)
    (perm : ops.Perm (forecast old p)) :
    Parallel.prepare old.size (sections ops) ∧
    (writes ops).Pairwise LinkDelta.Apart ∧ LinkDelta.Fits old.size (writes ops) ∧
    ByteStore.batch old (writes ops) = some p.out ∧
    ∀ stride (order : List Write), order.Perm (splitAll stride (writes ops)) →
      ByteStore.batch old order = some p.out := by
  obtain ⟨_,_,_,_,_,pass,repair,_⟩ := Predict.sound made
  simp only [Selection.preflight,Bool.and_eq_true] at pass
  have ready := pass.1.1.1.1
  have sectionsOk := Queue.safe (perm.map Operation.copy) (safe ready)
  have wp : (writes ops).Perm (Selection.requests (bytes old) p.edits) := by
    rw [← selected]
    exact perm.flatMap_right _
  obtain ⟨apart,fits,_⟩ := Selection.safe ready
  have sep := (wp.pairwise_iff (R := LinkDelta.Apart) (fun h => Or.symm h)).mpr apart
  have room : LinkDelta.Fits old.size (writes ops) := fun w h => fits w (wp.mem_iff.mp h)
  have schedule : ∀ stride (order : List Write), order.Perm (splitAll stride (writes ops)) →
      ByteStore.batch old order = some p.out := by
    intro stride order h
    exact repair.schedule stride order (h.trans (wp.flatMap_right (fun w : Write => pieces stride w.offset w.bytes)))
  obtain ⟨_,serial,split,_⟩ := Parallel.complete old sep room
    (List.Perm.refl (splitAll 8192 (writes ops)))
  exact ⟨sectionsOk,sep,room,serial.trans (split.symm.trans (schedule _ _ (.refl _))),schedule⟩

end LinkPatch.Mixed
