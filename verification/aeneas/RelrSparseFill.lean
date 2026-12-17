import RelrSparseLoops

/-! Link the extracted transfer log to the independent compaction model.
The input holes are the collected, ascending indices of the deleted rows. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode InPlace Reader Edit alloc.vec Dual.Compact

private theorem successful {α β : Type} {a : Result α} {k : α → Result β} {b : β}
    (h : (do let x ← a; k x) = ok b) : ∃ x, a = ok x ∧ k x = ok b := by
  cases a <;> simp_all

-- The unchecked translation inlines the two arithmetic binds.
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 1300000 in
theorem sparseTransfers (gone : Rela → Bool) (s : Slice Rela) (h : Vec Std.Usize) (c : Vec Rela)
    (indices : h.val.map UScalar.val = holes gone 0 s.val)
    (room : s.val.length + c.val.length ≤ Std.Usize.max) :
    ∃ n log, sparse_fill s h c = ok (some (n, log)) ∧
      n.val = split gone s.val c.val ∧ seen log = sparse gone s.val c.val := by
  have len : (holes gone 0 s.val).length = h.val.length := by rw [← indices, List.length_map]
  have le : h.val.length ≤ s.val.length := by
    rw [← len]
    exact Nat.le.intro (holes_length gone s.val 0)
  obtain ⟨⟨n,f⟩, shape, count, amount⟩ := returned
    (sparseShape s.len h.len c.len (by simpa using le) (by simpa using room))
  simp only [Slice.len_val, Vec.len_val] at count amount
  change n.val = s.val.length - h.val.length + c.val.length at count
  change f.val = min h.val.length c.val.length at amount
  have nval : n.val = split gone s.val c.val := by rw [(hole_balance gone _ _).1, len, count]
  obtain ⟨v, first, hv⟩ := pairs h.deref c.deref 0 h.val c.val
    (by simp [Vec.deref]) (by simp [Vec.deref]) (Vec.new _) (by simp)
  have vlen := congrArg List.length hv
  simp [seen] at vlen
  obtain ⟨t, cut, tval, _⟩ := returned (Vec.index_RangeFrom_spec c ⟨f⟩ (by simp; omega))
  obtain ⟨u, second, hu⟩ := extra t s.len 0#usize 0 (c.val.drop f.val)
    (by simpa using tval) v (by simp; omega) (by simp; omega)
  have ulen := congrArg List.length hu
  simp [seen] at ulen
  obtain ⟨d, skip, dval, _⟩ := returned (Vec.index_RangeFrom_spec h ⟨f⟩ (by simp; omega))
  have dest := destinations d n
  rw [dval, List.map_drop] at dest
  have sorted := Sparse.ascending gone s.val 0
  rw [← indices] at sorted
  have src := sources h n s.len sorted
  have plan := Sparse.transfer_exact gone s.val c.val
  dsimp only at plan
  rw [← indices, List.length_map, ← nval, ← amount] at plan
  unfold Sparse.transfer at plan
  simp only [Option.bind_eq_bind] at plan
  let dst := ((h.val.map UScalar.val).drop f.val).filter fun i => decide (i < n.val)
  let fromEnd := (List.range' n.val (s.val.length - n.val)).reverse.filter fun i =>
    !decide (i ∈ h.val.map UScalar.val)
  cases donation : Sparse.donate (fun j => s.val[j]?) dst fromEnd with
  | none =>
    unfold dst fromEnd at donation
    rw [donation] at plan
    simp at plan
  | some rows =>
    have enough : v.val.length + (c.val.drop f.val).length + dst.length ≤ Std.Usize.max := by
      have limit : dst.length ≤ ((h.val.map UScalar.val).drop f.val).length := List.length_filter_le _ _
      simp only [List.length_map, List.length_drop] at limit ⊢
      omega
    obtain ⟨w, third, hw⟩ := donors s n u dest src donation (by
      change u.val.length + dst.length ≤ _
      simp only [List.length_drop] at enough
      omega)
    refine ⟨n,w,?_,nval,?_⟩
    · unfold sparse_shape at shape
      obtain ⟨diff, sub, shape⟩ := successful shape
      obtain ⟨sum, add, shape⟩ := successful shape
      try simp only [lift, ok.injEq] at sub add
      try subst diff
      try subst sum
      simp only [lift, bind_ok, ok.injEq, Prod.mk.injEq] at shape
      unfold sparse_fill
      try simp only [sub, add, bind_ok]
      simp only [bind_ok, lift, shape.1, shape.2, core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
        alloc.vec.IntoIteratorSharedVec.into_iter,
        core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default,
        core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default,
        core.iter.traits.iterator.Iterator.filter.default]
      unfold id at first second
      rw [first, bind_ok]
      simp [cut, skip, second]
      exact third
    · unfold dst fromEnd at donation
      rw [donation] at plan
      simp at plan
      rw [hw, hu, hv]
      simpa [seen, amount, List.length_drop] using plan

#print axioms sparseTransfers
end Relr.Extracted
