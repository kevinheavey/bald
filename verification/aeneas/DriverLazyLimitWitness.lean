import DriverLazyLimitRead

/-! Sharpness on a one-shard table. Choose the stored confirmation
and Bloom bit from whatever the external calls actually return. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table bald_resolve_lazy_shard
namespace DriverLazyLimit
set_option maxHeartbeats 3000000

variable {σ : Type} [Foreign σ] [Calls σ]

/-- At the threshold, replacing the inclusive cut with a strict one
would lose a real lookup. A longer query misses on that same table,
even if the two hash functions both collide. -/
theorem sharp (base : LazyTable) (k : bald_input_name.NameHashKeys)
    (a b : Slice Std.U8) (short : a.val.length = 129) (long : b.val.length = 130)
    {h c j d : Std.U64}
    (ha : bald_resolve_types.name_hash a = ok h) (ca : bald_resolve_types.name_confirm k a = ok c)
    (hb : bald_resolve_types.name_hash b = ok j) (cb : bald_resolve_types.name_confirm k b = ok d) :
    ∃ (t : LazyTable) (z : Std.Usize) (ref : EntryRef),
      t.batch_name_limit 8191#usize = ok core.num.Usize.MAX ∧
      t.batch_name_limit 8192#usize = ok z ∧ z.val = a.val.length ∧
      t.entry_by_name k a = ok (some ref) ∧ t.entry_by_name k b = ok none := by
  obtain ⟨i,m,slotEq,lt,nz⟩ := slot h
  let e : LazyEntry := ⟨c,⟨⟨4#usize,by scalar_tac⟩⟩,129#u32⟩
  let sh : Shard := ⟨3#usize,[e],fun _ => [⟨e,List.mem_singleton_self _⟩]⟩
  let t := { base with
    shards := alloc.vec.Vec.from [sh] (by scalar_tac)
    shard_mask := 0#usize
    bloom := alloc.vec.Vec.from (List.replicate 8192 m) (by rw [List.length_replicate]; scalar_tac) }
  have bloom : t.bloom.val = List.replicate 8192 m := by
    dsimp only [t]
    rw [alloc.vec.Vec.from_val]
  have words : 8192 ≤ t.bloom.val.length := by rw [bloom,List.length_replicate]
  have size : t.shard_mask.val < t.shards.val.length := by change 0 < 1; decide
  have cap : capacity t.shards.val = 3 := by
    change (([3#usize].map UScalar.val).sum) = 3
    simp
  obtain ⟨z,cut,value⟩ := policy t 8192#usize (by decide)
    (by rw [cap]; scalar_tac)
  have exactLen : z.val = 129 := by
    rw [value,cap,ite_eq_right (by decide)]
    change peak [width e] = 129
    rw [peak,peak,widened]
    rfl
  refine ⟨t,z,⟨e.ordinal,()⟩,cutoff t _ (by decide),cut,exactLen.trans short.symm,?_,
    rejected words size hb cb cut (by omega)⟩
  have read : t.bloom.index_usize i = ok m := by
    have atIndex : t.bloom.val[i.val]? = some m := by
      rw [bloom]
      rw [List.getElem?_replicate,ite_eq_left lt]
    simp [alloc.vec.Vec.index_usize,atIndex]
  have marked : t.may_contain h = ok true := by
    have both : m &&& m = m := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and,Nat.and_self]
    simp only [LazyTable.may_contain,slotEq,bind_ok,alloc.vec.Vec.index_slice_index,lift]
    simp [read,both,nz]
  have shard : t.shards.index_usize (index t h) = ok sh := by
    have idx : (index t h).val = 0 := by
      rw [index,UScalar.val_and]
      exact Nat.eq_zero_of_le_zero Nat.and_le_right
    have atIndex : t.shards.val[(index t h).val]? = some sh := by rw [idx]; rfl
    simp [alloc.vec.Vec.index_usize,atIndex]
  have hit : t.probe h c a.len = ok (some e) := by
    have yes : sameKey c a.len e = true := by simp [sameKey,e,Slice.len,short]
    rw [probe,shard,bind_ok]
    change ok ([e].find? (sameKey c a.len)) = _
    simp [List.find?,yes]
  simp [LazyTable.entry_by_name,ha,marked,ca,hit,core.option.Option.map,
    P.Insts.CoreOpsFunctionFnOnceTupleSharedTableLazyEntryEntryRef.call_once,EntryRef.new]

#print axioms sharp
end DriverLazyLimit
