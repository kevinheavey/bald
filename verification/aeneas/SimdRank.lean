import Rank
import SimdCommon

open Aeneas Aeneas.Std Result ControlFlow Error rank

namespace Rank

/-- Count set bits strictly below bit n, starting at the least significant bit. -/
def below (x : BitVec 64) : Nat → Nat
  | 0 => 0
  | n+1 => below x n + (x.getLsbD n).toNat

theorem below_le (x : BitVec 64) (n : Nat) : below x n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [below]
    cases x.getLsbD i <;> simp <;> omega

theorem mono (x : BitVec 64) : Monotone (below x) :=
  monotone_nat_of_le_succ fun n => by rw [below]; omega

private theorem count_aux (x : BitVec 64) (n acc : Nat) :
    x.cpopNatRec n acc = acc + below x n := by
  induction n generalizing acc with
  | zero => simp [BitVec.cpopNatRec, below]
  | succ i ih => rw [BitVec.cpopNatRec, ih, below]; omega

theorem count (x : Std.U64) : (core.num.U64.count_ones x).val = below x.bv 64 := by
  change (x.bv.cpop.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.cpop, BitVec.toNat_ofNat, count_aux, Nat.zero_add]
  have h := below_le x.bv 64
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem shift (x : BitVec 64) (k n : Nat) (h : n ≤ 64) :
    below (x <<< k) n = below x (n - k) := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, ih (by omega), BitVec.getLsbD_shiftLeft]
    by_cases b : n < k
    · simp [b, show n - k = 0 by omega, show n+1-k = 0 by omega]
    · rw [show n+1-k = n-k+1 by omega, below]
      simp [b, show n < 64 by omega]

abbrev Words := Slice Std.U64
abbrev Table := Slice Std.U32

/-- The rank at a word boundary counts the set bits in all earlier words. -/
def prefixCount (w : Words) : Nat → Nat
  | 0 => 0
  | n+1 => prefixCount w n + below w.val[n]!.bv 64

theorem prefixMono (w : Words) : Monotone (prefixCount w) :=
  monotone_nat_of_le_succ fun n => by rw [prefixCount]; omega

def rankAt (w : Words) (i : Nat) :=
  prefixCount w (i / 64) + below w.val[i / 64]!.bv (i % 64)

theorem rankBound (w : Words) (i : Nat) (h : i / 64 < w.val.length) :
    rankAt w i ≤ prefixCount w w.val.length := by
  apply Nat.le_trans _ (prefixMono w (show i / 64 + 1 ≤ w.val.length from h))
  rw [rankAt, prefixCount]
  exact Nat.add_le_add_left (mono _ (by omega)) _

def Filled (w : Words) (t : Table) (n : Nat) :=
  t.val.length = w.val.length + 1 ∧ ∀ j < n, t.val[j]!.val = prefixCount w j

private theorem add (a b : Std.U32) (h : a.val + b.val < 2^31) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .U32 _ = ok c ∧ _
  unfold UScalar.tryMk UScalar.tryMkOpt
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i hn
    simp at hn
    scalar_tac

private theorem get {T} [Inhabited T] (s : Slice T) (i : Std.Usize) (h : i.val < s.val.length) :
    core.slice.Slice.get_unchecked (core.slice.index.SliceIndexUsizeSlice T) s i =
      ok s.val[i.val]! := by
  simp [core.slice.Slice.get_unchecked, h, getElem!_pos]

private theorem word (w : Words) (t : Table) (i : Std.Usize)
    (ht : Filled w t (w.val.length+1)) (hi : i.val / 64 < w.val.length) :
    DenseRanks.word ⟨w, t⟩ i = ok (t.val[i.val/64]!, w.val[i.val/64]!) := by
  obtain ⟨q, hq, hv⟩ := Simd.divide i 64#usize (by simp)
  simp at hv
  have hw : q.val < w.val.length := by omega
  have hr : q.val < t.val.length := by have := ht.1; omega
  simp [DenseRanks.word, hq, UScalar.lt_equiv, get w q hw, get t q hr, hv, hi]

private theorem low (x : Std.U64) (i : Std.Usize) :
    ∃ (r k : Std.Usize) (tmp y : Std.U64), i % 64#usize = ok r ∧ 63#usize - r = ok k ∧
      x <<< k = ok tmp ∧ tmp <<< 1#i32 = ok y ∧
      (core.num.U64.count_ones y).val = below x.bv (i.val % 64) := by
  have rem : ∃ r, i % 64#usize = ok r ∧ r.val = i.val % (64#usize).val := by
    change ∃ r, UScalar.rem _ _ = ok r ∧ _
    simp only [UScalar.rem, show ((64#usize).val != 0) = true by simp, ite_true]
    exact ⟨_, rfl, BitVec.toNat_umod⟩
  obtain ⟨r, hr, hv⟩ := rem
  simp at hv
  obtain ⟨k, hk, he⟩ := Simd.minus 63#usize r (by simp; omega)
  simp at he
  have hs : x <<< k = ok (⟨x.bv <<< k.val⟩ : Std.U64) := by
    change UScalar.shiftLeft _ _ = _
    rw [UScalar.shiftLeft, ite_eq_left (show k.val < UScalarTy.U64.numBits by change k.val < 64; omega)]
    rfl
  refine ⟨r, k, _, ⟨x.bv <<< k.val <<< 1⟩, hr, hk, hs, rfl, ?_⟩
  · rw [count]
    change below (x.bv <<< k.val <<< 1) 64 = _
    rw [← BitVec.shiftLeft_add, shift _ _ _ le_rfl, show 64-(k.val+1) = i.val % 64 by omega]

private theorem index (w : Words) (t : Table) (i : Std.Usize)
    (ht : Filled w t (w.val.length+1)) (hi : i.val / 64 < w.val.length)
    (hc : prefixCount w w.val.length < 2^31) :
    ∃ z, DenseRanks.index ⟨w, t⟩ i = ok z ∧ z.val = rankAt w i.val := by
  obtain ⟨r, k, tmp, y, hr, hk, hs, hy, hv⟩ := low w.val[i.val/64]! i
  have eq := ht.2 (i.val/64) (by omega)
  have sum : t.val[i.val/64]!.val + (core.num.U64.count_ones y).val = rankAt w i.val := by
    rw [eq, hv, rankAt]
  have bound := lt_of_le_of_lt (rankBound w _ hi) hc
  obtain ⟨z, hz, he⟩ := add t.val[i.val/64]! (core.num.U64.count_ones y) (by omega)
  refine ⟨z, ?_, he.trans sum⟩
  simp only [DenseRanks.index, word w t i ht hi, bind_ok, hr, hk, lift]
  simp at hs hz
  simp [hs, hy, hz]

def tag := 2147483648#u32

def global (e : Std.U32) := (e &&& tag) ≠ 0#u32

/-- The low 31 bits of a global edge give its original symbol number. -/
def symbol (e : Std.U32) := (e &&& ~~~ tag).val

def rewriteEdge (w : Words) (e : Std.U32) : Std.U32 :=
  if (e &&& tag) ≠ 0#u32 then tag ||| (⟨BitVec.ofNat 32 (rankAt w (symbol e))⟩ : Std.U32)
  else e

private theorem flag : GcEdge.GLOBAL_BIT = ok tag := by unfold GcEdge.GLOBAL_BIT; rfl

private theorem limit : ∃ z, EDGE_INDEX_LIMIT = ok z ∧ z.val = 2^31 := by
  unfold EDGE_INDEX_LIMIT
  change ∃ z, UScalar.shiftLeft_IScalar _ _ = ok z ∧ _
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalarTy.numBits]
  have hb : 31 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with he|he <;> omega
  rw [ite_eq_left hb]
  refine ⟨_, rfl, ?_⟩
  change ((1#System.Platform.numBits) <<< 31).toNat = _
  rcases System.Platform.numBits_eq with he|he <;> rw [he] <;> rfl

private theorem cast (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  change (x.bv.setWidth System.Platform.numBits).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have hx : x.bv.toNat < 2^32 := x.bv.isLt
  rcases System.Platform.numBits_eq with he|he <;> rw [he] <;> omega

private theorem dense (x : Std.U32) (h : x.val < 2^31) :
    GcEdge.global_dense x = ok (tag ||| x) := by
  obtain ⟨z, hz, hv⟩ := limit
  simp [GcEdge.global_dense, lift, hz, flag, UScalar.lt_equiv, cast x, hv, show x.val < 2147483648 from h]

private theorem put (w : Words) (t : Table) (i : Std.Usize) (x : Std.U32)
    (ht : Filled w t i.val) (hi : i.val ≤ w.val.length) (hx : x.val = prefixCount w i.val) :
    ∃ t', Slice.update t i x = ok t' ∧ Filled w t' (i.val+1) := by
  have h : i.val < t.val.length := by have := ht.1; omega
  refine ⟨t.setAtNat i.val x, ?_, ?_, ?_⟩
  · simp [Slice.update, h, Slice.setAtNat]
  · simp [Slice.setAtNat, ht.1]
  · intro j hj
    rw [Slice.getElem!_Nat_setAtNat _ _ _ _ h]
    split
    · subst j; exact hx
    · exact ht.2 j (by omega)

private theorem build (w : Words) (t : Table) (i : Std.Usize) (acc : Std.U32)
    (hi : i.val ≤ w.val.length) (ht : Filled w t i.val) (ha : acc.val = prefixCount w i.val)
    (hc : prefixCount w w.val.length < 2^31) :
    ∃ r z, rank_and_renumber_inner_loop0 ⟨⟨w, i.val⟩, i⟩ t acc = ok (r, z) ∧
      Filled w r w.val.length ∧ z.val = prefixCount w w.val.length := by
  unfold rank_and_renumber_inner_loop0
  rw [loop.eq_def]
  by_cases h : i.val < w.val.length
  · obtain ⟨j, hj, hv⟩ := Scan.plus i 1#usize (by have := w.property; scalar_tac)
    simp at hv
    obtain ⟨r, hr, hfill⟩ := put w t i acc ht hi ha
    have sum : acc.val + (core.num.U64.count_ones w.val[i.val]!).val = prefixCount w j.val := by
      rw [count, ha, hv, prefixCount]
    have hjw : j.val ≤ w.val.length := by omega
    have hb := lt_of_le_of_lt (prefixMono w hjw) hc
    obtain ⟨z, hz, he⟩ := add acc (core.num.U64.count_ones w.val[i.val]!) (by omega)
    have ih := build w r j z hjw (hv.symm ▸ hfill) (he.trans sum) hc
    have hn : core.slice.iter.IteratorSliceIter.next ⟨w, i.val⟩ =
        ok (some w.val[i.val]!, ⟨w, i.val+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, h, getElem!_pos]
      rfl
    simp at hz
    simp [rank_and_renumber_inner_loop0.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
      hn, hj, hr, lift, hz, ← hv]
    simpa [rank_and_renumber_inner_loop0, rank_and_renumber_inner_loop0.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, lift] using ih
  · have he : i.val = w.val.length := by omega
    refine ⟨t, acc, ?_, he ▸ ht, he ▸ ha⟩
    simp [rank_and_renumber_inner_loop0.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, h]
termination_by w.val.length - i.val
decreasing_by simp at hv; omega

abbrev Edges := Slice GcEdge
abbrev Cursor := core.slice.iter.IterMut GcEdge

def Valid (w : Words) (e : Edges) :=
  ∀ j < e.val.length, global e.val[j]! → symbol e.val[j]! / 64 < w.val.length

private theorem edgeStep (w : Words) (t : Table) (e : Edges) (n : Nat) (back : Cursor → Cursor)
    (ht : Filled w t (w.val.length+1)) (hc : prefixCount w w.val.length < 2^31)
    (hv : Valid w e) (hn : n < e.val.length) :
    rank_and_renumber_inner_loop1.body w t ⟨e, n⟩ back = ok (cont (⟨e, n+1⟩,
      fun it => back ⟨it.slice.setAtNat n (rewriteEdge w e.val[n]!), it.i⟩)) := by
  have next : core.slice.iter.IteratorIterMut.next ⟨e, n⟩ =
      ok (some e.val[n]!, ⟨e, n+1⟩, fun it o => match o with
        | none => it
        | some x => ⟨it.slice.setAtNat n x, it.i⟩) := by
    simp [core.slice.iter.IteratorIterMut.next, hn, getElem!_pos]
    exact ⟨rfl, by funext it o; cases o <;> rfl⟩
  let x := e.val[n]!
  let i := UScalar.cast .Usize (x &&& ~~~ tag)
  have hval : i.val = symbol x := cast _
  have read : GcEdge.global_index x = ok (if (x &&& tag) ≠ 0#u32 then some i else none) := by
    simp [GcEdge.global_index, flag, lift, core.bool.Bool.then_some, i]
  simp only [rank_and_renumber_inner_loop1.body, next, bind_ok]
  by_cases h : (x &&& tag) ≠ 0#u32
  · have hi : i.val / 64 < w.val.length := by rw [hval]; exact hv n hn h
    obtain ⟨z, hz, he⟩ := index w t i ht hi hc
    have bound : z.val < 2^31 := he ▸ lt_of_le_of_lt (rankBound w _ hi) hc
    have eq : (⟨BitVec.ofNat 32 (rankAt w (symbol x))⟩ : Std.U32) = z := by
      rw [← hval, ← he]
      apply UScalar.eq_of_val_eq
      change (BitVec.ofNat 32 z.val).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z.val < 2^32 from z.hBounds)]
    rw [ite_eq_left h] at read
    have heq : rewriteEdge w x = tag ||| z := by rw [rewriteEdge, ite_eq_left h, eq]
    simp [show e.val[n]?.getD default = x by simp [x], read, hz, dense z bound, heq]
  · rw [ite_eq_right h] at read
    have heq : rewriteEdge w x = x := by rw [rewriteEdge, ite_eq_right h]
    simp [show e.val[n]?.getD default = x by simp [x], read, heq]

/-- The iterator's backward function writes the new values as the borrows end. -/
private theorem renumber (w : Words) (t : Table) (e : Edges) (n : Nat) (back : Cursor → Cursor)
    (ht : Filled w t (w.val.length+1)) (hc : prefixCount w w.val.length < 2^31)
    (hv : Valid w e) (hn : n ≤ e.val.length) :
    ∃ it f, ∃ (out : Edges), rank_and_renumber_inner_loop1 ⟨e, n⟩ back w t = ok (it, f) ∧
      f it = back ⟨out, e.val.length⟩ ∧ out.val.length = e.val.length ∧
      ∀ j < e.val.length, out.val[j]! = if j < n then e.val[j]! else rewriteEdge w e.val[j]! := by
  unfold rank_and_renumber_inner_loop1
  rw [loop.eq_def]
  by_cases h : n < e.val.length
  · let x := rewriteEdge w e.val[n]!
    obtain ⟨it, f, s, hl, hf, hs, post⟩ := renumber w t e (n+1)
      (fun it => back ⟨it.slice.setAtNat n x, it.i⟩) ht hc hv h
    refine ⟨it, f, s.setAtNat n x, ?_, hf, ?_, ?_⟩
    · simp [edgeStep w t e n back ht hc hv h]
      simpa [rank_and_renumber_inner_loop1, x] using hl
    · simp [Slice.setAtNat, hs]
    · intro j hj
      have hb : n < s.length := by change n < s.val.length; omega
      rw [Slice.getElem!_Nat_setAtNat _ _ _ _ hb, post j hj]
      by_cases he : j = n
      · subst j; simp [x]
      · simp [he, show j < n+1 ↔ j < n by omega]
  · have he : n = e.val.length := by omega
    refine ⟨⟨e, n⟩, back, e, ?_, by rw [he], rfl, fun j hj => ?_⟩
    · simp [rank_and_renumber_inner_loop1.body, core.slice.iter.IteratorIterMut.next, h]
    · rw [ite_eq_left (by omega)]
termination_by e.val.length - n
decreasing_by omega

private theorem newRanks (w : Words) (t : Table) (h : t.val.length = w.val.length+1) :
    DenseRanks.new w t = ok ⟨w, t⟩ := by
  obtain ⟨i, hi, hv⟩ := Scan.plus w.len 1#usize (by have := t.property; scalar_tac)
  have he : t.len = i := by apply UScalar.eq_of_val_eq; simpa [hv] using h
  simp [DenseRanks.new, hi, he]

/-- Every table entry, including the sentinel, is the number of preceding set bits.
Local edges are unchanged. Each global edge is tagged with its exclusive rank. -/
theorem correct (w : Words) (t : Table) (e : Edges)
    (hsize : t.val.length = w.val.length + 1)
    (hcap : prefixCount w w.val.length < 2^31) (hvalid : Valid w e) :
    ∃ r out, rank_and_renumber_inner w t e = ok (r, out) ∧
      Filled w r (w.val.length+1) ∧ out.val.length = e.val.length ∧
      ∀ j < e.val.length, out.val[j]! = rewriteEdge w e.val[j]! := by
  obtain ⟨s, z, hb, hs, hz⟩ := build w t 0#usize 0#u32 (by simp)
    ⟨hsize, by simp⟩ (by simp [prefixCount]) hcap
  have hl : w.len.val = w.val.length := by simp
  obtain ⟨r, hr, ht⟩ := put w s w.len z (by rwa [hl]) (by omega) (by rwa [hl])
  rw [hl] at ht
  obtain ⟨it, f, out, he, hf, ho, post⟩ := renumber w r e 0 (fun it => it) ht hcap hvalid (by omega)
  refine ⟨r, out, ?_, ht, ho, by simpa using post⟩
  simp at hb
  simp [rank_and_renumber_inner, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, hb, hr, newRanks w r ht.1,
    MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, he, hf]

#print axioms correct

end Rank
