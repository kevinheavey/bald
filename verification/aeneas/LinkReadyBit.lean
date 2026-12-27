import LinkKeyRanges

/-! Rust allocates one 64-bit ready word for each full or partial
group of slots. The position calculation is zero-based, unlike the
one-based archive key bitmap. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_shard_state
namespace LinkReference.Ready
set_option maxHeartbeats 3100000

def span (n : Nat) := (n + 63) / 64

theorem create (n : Std.Usize) :
    ∃ z, InitializedGlobals.impl.new n = ok z ∧ z.count.val = 0 ∧
      z.words.val = List.replicate (span n.val) 0#u64 := by
  obtain ⟨m,call,lo,hi⟩ := Keys.returned (UScalar.div_ceil.spec_bounds n 64#usize (by decide))
  have len : m.val = span n.val := by
    simp at lo hi
    unfold span
    omega
  obtain ⟨words,init,eq,_⟩ := Keys.returned
    (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 m rfl)
  refine ⟨⟨words,0#usize⟩,?_,rfl,?_⟩
  · rw [InitializedGlobals.impl.new,core.num.Usize.div_ceil,call,bind_ok,init,bind_ok]
  · rw [eq,len]

theorem position (id : Std.U32) :
    ∃ w, InitializedGlobals.impl.position id = ok (w,Keys.flag (id.val%64)) ∧
      w.val = id.val/64 := by
  let c := UScalar.cast .Usize id
  obtain ⟨w,div,q⟩ := UScalar.div_spec c (y := 64#usize) (by decide)
  obtain ⟨s,rem,r⟩ := Keys.returned (UScalar.rem_spec c (y := 64#usize) (by decide))
  have off : s.val = id.val%64 := by rw [r,Keys.wide]; rfl
  have shift : 1#u64 <<< s = ok (Keys.flag (id.val%64)) := by
    change UScalar.shiftLeft 1#u64 s.val = _
    rw [off,UScalar.shiftLeft,ite_eq_left (show id.val%64 < UScalarTy.U64.numBits from
      Nat.mod_lt _ (by decide))]
    rfl
  refine ⟨w,?_,by rw [q,Keys.wide]; rfl⟩
  rw [InitializedGlobals.impl.position,ShardGlobalId.impl.index,bind_ok,div,bind_ok,rem,bind_ok]
  simp only [Keys.bothShl shift,bind_ok]

theorem inside {i n : Nat} (lt : i < n) : i/64 < span n := by
  unfold span
  omega

theorem test (word : Std.U64) (i : Nat) :
    (word &&& Keys.flag (i%64) = 0#u64) ↔ word.bv.getLsbD (i%64) = false := by
  rw [UScalar.eq_equiv_bv_eq]
  change word.bv &&& Wasm.Marks.single (i%64) = 0 ↔ _
  simpa using not_congr (Wasm.Marks.fires word.bv (i%64) (Nat.mod_lt _ (by decide)))

theorem set (word : Std.U64) (i j : Nat) :
    (word ||| Keys.flag (i%64)).bv.getLsbD (j%64) = true ↔
      word.bv.getLsbD (j%64) = true ∨ j%64 = i%64 :=
  Wasm.Marks.mark _ _ _ (Nat.mod_lt _ (by decide))

end LinkReference.Ready
