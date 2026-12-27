import DriverNoteCopyProjection

namespace DriverNoteCopy
open Aeneas Aeneas.Std Result bald_output_notes DriverHeaderNote

private theorem lent (out : Image) (a b : Usize) (le : a.val ≤ b.val)
    (fits : b.val ≤ out.bytes.ptr.val.length) :
    ∃ (s : Slice U8) (back : Slice U8 → Image),
      bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut
        out { start := a, «end» := b } = ok (s,back) ∧
      s.val = out.bytes.ptr.val.slice a.val b.val ∧
      ∀ x, (back x).bytes.ptr.val = out.bytes.ptr.val.setSlice! a.val x.val := by
  unfold bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  have c : a ≤ b ∧ b.val ≤ out.bytes.ptr.length := ⟨by scalar_tac,fits⟩
  rw [ite_eq_left c]
  simp only [bind_ok,uncurry_apply_pair]
  exact ⟨_,_,rfl,by simp,fun x => Slice.from_val _ _⟩

/-- The nonempty branch writes the payload and then stops. -/
theorem one (out : Image) (it : alloc.vec.into_iter.IntoIter NoteBytes.Piece)
    (a : Usize) (v : alloc.vec.Vec U8) (single : it.val = [(a,v)])
    (fits : a.val + v.val.length ≤ out.bytes.ptr.val.length) :
    ∃ s n, write_notes_loop it out = ok (s,n) ∧
      s.val = out.bytes.ptr.val.setSlice! a.val v.val := by
  have step : ∃ tail, alloc.vec.into_iter.IteratorIntoIter.next it =
      ok (some (a,v),tail) ∧ tail.val = [] := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · simp_all
    · rename_i e
      cases e.symm.trans single
      exact ⟨_,rfl,by simp⟩
  obtain ⟨tail,next,nil⟩ := step
  obtain ⟨b,checked,wrap,sum⟩ := Straight.plusSize a (alloc.vec.Vec.len v) (by scalar_tac)
  simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at sum
  obtain ⟨s,back,lend,part,put⟩ := lent out a b (by omega) (by omega)
  have copied : core.slice.Slice.copy_from_slice core.marker.CopyU8 s v.deref = ok v.deref := by
    unfold core.slice.Slice.copy_from_slice
    apply ite_eq_left
    apply UScalar.eq_of_val_eq
    simp [part,alloc.vec.Vec.deref,List.slice]
    omega
  have more := stop (back v.deref) tail nil
  have body : write_notes_loop.body it out = ok (.cont (tail,back v.deref)) := by
    unfold write_notes_loop.body
    simp only [next,bind_ok,uncurry_apply_pair]
    have lifted : lift (Usize.wrapping_add a (alloc.vec.Vec.len v)) = ok b := by rw [wrap]; rfl
    clear wrap
    simp only [*,bind_ok,uncurry_apply_pair]
  unfold write_notes_loop at more ⊢
  rw [loop.eq_def]
  simp only [body,bind_ok,more]
  exact ⟨_,_,rfl,by simpa [alloc.vec.Vec.deref] using put v.deref⟩

namespace Cases

private def slot : NoteBytes.Section :=
  { «name» := Slice.new _, flags := 2#u64, sh_type := 7#u32, script_command := none,
    align := 4#u64, size := 36#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64,
    offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 0#u8,
    script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

private def own : Slice NoteBytes.Own := .from [(0#u32,0#u64,36#u64)] (by simp; scalar_tac)

private def image : Image :=
  ⟨⟨.from (List.replicate 36 0#u8) (by simp; scalar_tac),36#usize,()⟩⟩

private def blank : NoteLayout :=
  ⟨false,.from [slot] (by simp; scalar_tac),none,none,none,none,none,.X86_64⟩

private def changed : NoteLayout := {blank with build_id := some ⟨0#u32,20#usize⟩}

variable (σ : Type) [Foreign σ]

theorem absent : write_notes (σ := σ) image blank own = ok image :=
  unchanged σ image own ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl

private theorem piece :
    ∃ ps v, notes (σ := σ) changed own = ok ps ∧
      ps.val = [(0#usize,v)] ∧ v.val = NoteBytes.idHead 20 := by
  have h : Ordinary changed := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have room : NoteBytes.Room changed own.val := by
    apply h.room
    intro v hv
    change some _ = some v at hv
    cases hv
    refine ⟨⟨slot,rfl,?_⟩,by simp⟩
    change 0 + 0 ≤ Usize.max
    omega
  obtain ⟨o,run,head,present⟩ := NoteBytes.identity (own := own) room
  have yes := present ⟨0#u32,20#usize⟩ rfl (by
    intro x e
    change some slot = some x at e
    cases e
    change 7 ≠ 8
    decide)
  cases o with
  | none => contradiction
  | some q =>
    obtain ⟨v,e,⟨x,atRow,_,coord⟩,bytes⟩ := head q rfl
    change some _ = some v at e
    cases e
    change some slot = some x at atRow
    cases atRow
    have zero : q.1 = 0#usize := UScalar.eq_of_val_eq coord
    obtain ⟨ps,push,val⟩ := NoteBytes.add_run (alloc.vec.Vec.new _) (some q) (by simp; scalar_tac)
    rw [last σ h,run,bind_ok]
    exact ⟨ps,q.2,push,by rw [← zero]; exact val,bytes⟩

theorem changedRequest :
    field (some (⟨0#u32,.Hash .Sha1⟩ : Metadata BuildId)) (fun _ => 20#usize) =
      ok changed.build_id ∧
    ∃ out, write_notes (σ := σ) image changed own = ok out ∧
      out.bytes.ptr.val = NoteBytes.idHead 20 ++ List.replicate 20 0#u8 ∧ out ≠ image := by
  obtain ⟨ps,v,run,single,header⟩ := piece σ
  have len : v.val.length = 16 := by rw [header]; rfl
  obtain ⟨s,n,done,stored⟩ := one image ps 0#usize v single (by rw [len]; simp [image])
  rw [write_notes,run]
  simp only [alloc.vec.IntoIteratorVec.into_iter,alloc.vec.into_iter.IntoIter,bind_ok]
  have eq : s.val = NoteBytes.idHead 20 ++ List.replicate 20 0#u8 := by
    rw [stored,header]
    simp [List.setSlice!,image,show (NoteBytes.idHead 20).length = 16 by rfl]
  obtain ⟨_,project,_,rfl⟩ := transfer (some (⟨0#u32,.Hash .Sha1⟩ : Metadata BuildId)) (fun _ => 20#usize)
  refine ⟨project,⟨⟨s,n,()⟩⟩,?_,eq,?_⟩
  · simp only [image] at done ⊢
    simp only [done,bind_ok,uncurry_apply_pair]
  · intro same
    have bad := congrArg (fun i : Image => i.bytes.ptr.val.head?.map (·.val)) same
    change s.val.head?.map (·.val) = some 0 at bad
    rw [eq] at bad
    change some 4 = some 0 at bad
    contradiction

#print axioms one
#print axioms absent
#print axioms changedRequest
end Cases
end DriverNoteCopy
