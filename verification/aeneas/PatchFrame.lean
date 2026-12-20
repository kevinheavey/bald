import PatchHeader

/-! Split the encoded buffer into the body, the count and the complete
remaining slice before checking the count or reading a single row. -/
open Aeneas Aeneas.Std Result patch Evidence.Field
namespace Wasm.Patch

def consume (b : Data) (n : Std.Usize) (s : Bytes) : Result Decoded := do
  let count ← s.len / 21#usize
  if count != n then ok none else
  let extra ← s.len % 21#usize
  if extra != 0#usize then ok none else
  let (rows,_) ← core.slice.Slice.as_chunks 21#usize s
  let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rows
  decode_loop iter b (alloc.vec.Vec.new Reloc)

def frame (body : Bytes) (n : Std.Usize) (rest : List Std.U8) :=
  (word body.len).val ++ body.val ++ (word n).val ++ rest

private theorem lastPart (s t : Bytes) (i : Std.Usize) (front : List Std.U8)
    (eq : s.val = front ++ t.val) (pos : i.val = front.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨i⟩ =
      ok (some t) := by
  simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    Slice.drop,eq,pos]

theorem separate (s body : Bytes) (n : Std.Usize) (rest : Bytes)
    (eq : s.val = frame body n rest.val) :
    ∃ b, b.val = body.val ∧ decode s = consume b n rest := by
  have cap := Slice.length_ineq s
  rw [eq] at cap
  simp [frame] at cap
  obtain ⟨j,sumJ,jv⟩ := plus 8#usize body.len (by simp; omega)
  simp at jv
  obtain ⟨k,sumK,kv⟩ := plus j 8#usize (by simp; omega)
  simp at kv
  obtain ⟨x,checked,xv⟩ := returned (UScalar.add_spec (x := j) (y := 8#usize) (by rw [UScalar.max_USize_eq]; simp; omega))
  have same : x = k := UScalar.eq_of_val_eq (by simp at xv; omega)
  subst x
  have head := header s body.len (body.val ++ (word n).val ++ rest.val)
    (by simp [eq,frame,List.append_assoc])
  have data := inside s 8#usize j body (word body.len).val ((word n).val ++ rest.val)
    (by simp [eq,frame,List.append_assoc]) (by simp) (by simpa using jv)
  have count := inside s j k (word n).to_slice ((word body.len).val ++ body.val) rest.val
    (by simpa [frame,Array.to_slice] using eq) (by simp [jv]) (by simp [kv])
  have more := lastPart s rest k ((word body.len).val ++ body.val ++ (word n).val)
    eq (by simp [kv,jv,Nat.add_assoc])
  obtain ⟨b,toVec,eb⟩ := returned (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 body (by intros; rfl))
  refine ⟨b,congrArg Slice.val eb.symm,?_⟩
  unfold first at head
  unfold get at data count
  change j + 8#usize = ok k at checked
  simp only [decode,head,core.option.Try.branch,bind_ok,readSize,core.result.Result.ok,lift,
    sumJ,data,toVec,sumK,count,asArray,readWord,OverflowMode.addSize checked,more]
  rfl

#print axioms separate

end Wasm.Patch
