import LinkScatterRows
import KeyNumbers

/-! The translated Rust prefix loop produces the seventeen boundaries
of a file's stable counting sort. Every intermediate u32 addition fits
whenever the file's entire nonlocal suffix does. -/
open Aeneas Aeneas.Std Result ControlFlow KeyNumbers
namespace LinkReference.Scatter
set_option maxHeartbeats 3200000

abbrev Counts := Std.Array Std.U32 16#usize
abbrev Offsets := Std.Array Std.U32 17#usize

variable {α : Type} {shard : α → Nat} {xs : List α}

def counts (shard : α → Nat) (xs : List α) : Counts :=
  Std.Array.from ((List.range 16).map fun i => Keys.narrow (bucket shard xs i).length) (by simp)

def Prefix (shard : α → Nat) (xs : List α) (out : Slice Std.U32) (i : Nat) : Prop :=
  out.val.length = 17 ∧ ∀ k ≤ i, out.val[k]? = some (Keys.narrow (offset shard xs k))

def Complete (shard : α → Nat) (xs : List α) (out : Offsets) : Prop :=
  ∀ i ≤ 16, ∃ x : Std.U32, out.val[i]? = some x ∧ x.val = offset shard xs i

private theorem read {s : Slice Std.U32} {i : Std.Usize} {x : Std.U32}
    (hit : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  simp [Slice.index_usize,inside]

private theorem next {i j : Std.Usize} (lt : i.val < 16) (eq : j.val = i.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i,16#usize⟩ =
      ok (some i,⟨j,16#usize⟩) := by
  have small : i.val < UScalar.max .Usize := by scalar_tac
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,
    core.cmp.impls.PartialOrdUsize.lt,core.iter.range.UScalarStep.forward_checked,lt,small]
  apply UScalar.eq_of_val_eq
  simp [eq]

/-- The checked loop adds the count first. The unchecked loop increments
the index first. Both translated additions have the checked result whenever
the index and prefix bounds below establish success. -/
private theorem additions {i j : Std.Usize} {x y z : Std.U32}
    (inc : i + 1#usize = ok j) (sum : x + y = ok z) :
    i + 1#usize = ok j ∧ x + y = ok z ∧
    lift (Std.Usize.wrapping_add i 1#usize) = ok j ∧
    lift (Std.U32.wrapping_add x y) = ok z := by
  have index := UScalar.add_equiv i 1#usize
  have prefixSum := UScalar.add_equiv x y
  rw [inc] at index
  rw [sum] at prefixSum
  have h : Std.Usize.wrapping_add i 1#usize = j :=
    (UScalar.eq_equiv_bv_eq _ _).mpr index.2.2.symm
  have k : Std.U32.wrapping_add x y = z :=
    (UScalar.eq_equiv_bv_eq _ _).mpr prefixSum.2.2.symm
  exact ⟨inc,sum,by rw [h]; rfl,by rw [k]; rfl⟩

private theorem advance (fit : xs.length < 2^32) {out : Slice Std.U32} {i j : Std.Usize}
    (inv : Prefix shard xs out i.val) (lt : i.val < 16)
    (inc : i + 1#usize = ok j) (eq : j.val = i.val + 1) :
    ∃ out', shard_offsets_loop.body (Std.Array.to_slice (counts shard xs)) ⟨i,16#usize⟩ out =
        ok (cont (⟨j,16#usize⟩,out')) ∧ Prefix shard xs out' j.val := by
  have count : (Std.Array.to_slice (counts shard xs)).val[i.val]? =
      some (Keys.narrow (bucket shard xs i.val).length) := by
    simp [counts,Std.Array.to_slice,lt]
  have sum : Keys.narrow (offset shard xs i.val) + Keys.narrow (bucket shard xs i.val).length =
      ok (Keys.narrow (offset shard xs j.val)) := by
    apply Keys.add
    have small : (bucket shard xs i.val).length < 2^32 := (List.length_filter_le ..).trans_lt fit
    rw [Keys.narrow_val ((offset_le ..).trans_lt fit),
      Keys.narrow_val small,
      Keys.narrow_val ((offset_le ..).trans_lt fit),eq,step]
  have room : j.val < out.val.length := by rw [inv.1]; omega
  refine ⟨out.set j (Keys.narrow (offset shard xs j.val)),?_,by simp [inv.1],?_⟩
  · rw [shard_offsets_loop.body,next lt eq,bind_ok]
    change Std.bind (Slice.index_usize out i) _ = _
    simp only [read (inv.2 _ le_rfl),read count,bind_ok,additions inc sum,Keys.changed _ _ _ room]
  · intro k le
    rw [Slice.set_val_eq]
    by_cases endAt : j.val = k
    · subst k
      simp [room]
    · rw [List.getElem?_set_ne endAt]
      exact inv.2 k (by omega)

private theorem run (fit : xs.length < 2^32) (i : Std.Usize) (n : Nat)
    (left : i.val + n = 16) (out : Slice Std.U32) (inv : Prefix shard xs out i.val) :
    ∃ s, shard_offsets_loop ⟨i,16#usize⟩ (Std.Array.to_slice (counts shard xs)) out = ok s ∧
      Prefix shard xs s 16 := by
  induction n generalizing i out with
  | zero =>
    have eq : i = 16#usize := by apply UScalar.eq_of_val_eq; simp; omega
    subst i
    refine ⟨out,?_,inv⟩
    unfold shard_offsets_loop
    rw [loop.eq_1]
    simp [shard_offsets_loop.body,core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,
      core.cmp.impls.PartialOrdUsize.lt]
  | succ n ih =>
    obtain ⟨j,inc,eq⟩ := Keys.following i (by scalar_tac)
    obtain ⟨s,call,pre⟩ := advance fit inv (by omega) inc eq
    obtain ⟨v,tail,full⟩ := ih j (by omega) s pre
    refine ⟨v,?_,full⟩
    unfold shard_offsets_loop
    rw [loop.eq_1]
    simp only [call,bind_ok]
    exact tail

theorem offsets (shard : α → Nat) (xs : List α) (fit : xs.length < 2^32) :
    ∃ out, shard_offsets (counts shard xs) = ok out ∧ Complete shard xs out := by
  let a := Std.Array.repeat 17#usize 0#u32
  have initial : Prefix shard xs (Std.Array.to_slice a) 0 := by
    refine ⟨by simp [a,Std.Array.to_slice],?_⟩
    intro k zero
    rw [Nat.eq_zero_of_le_zero zero,offset_zero]
    rfl
  obtain ⟨s,call,full⟩ := run fit 0#usize 16 rfl _ initial
  refine ⟨Std.Array.from_slice a s,?_,?_⟩
  · simp only [shard_offsets,Std.Array.to_slice_mut,lift,bind_ok,bald_resolve_types.NSHARDS]
    change (do
      let v ← shard_offsets_loop ⟨0#usize,16#usize⟩ (Std.Array.to_slice (counts shard xs))
        (Std.Array.to_slice a)
      ok (Std.Array.from_slice a v)) = _
    rw [call,bind_tc_ok]
  · intro i hi
    rw [Std.Array.from_slice_val _ _ full.1]
    exact ⟨_,full.2 i hi,Keys.narrow_val ((offset_le ..).trans_lt fit)⟩

/-- Empty middle buckets keep the first prefix. The last bucket must
contribute its two rows to the sentinel. Moving a row to bucket zero
cannot preserve this directory, even though the total is unchanged. -/
theorem offsets_control :
    ∃ out, shard_offsets (counts id [15,0,15]) = ok out ∧
      out.val[1]? = some (Keys.narrow 1) ∧ out.val[15]? = some (Keys.narrow 1) ∧
      out.val[16]? = some (Keys.narrow 3) ∧ ¬ Complete id [0,0,15] out := by
  obtain ⟨out,call,full⟩ := offsets id [15,0,15] (by decide)
  have atIndex (i : Nat) (hi : i ≤ 16) :
      out.val[i]? = some (Keys.narrow (offset id [15,0,15] i)) := by
    obtain ⟨x,hit,val⟩ := full i hi
    rw [hit]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val,Keys.narrow_val ((offset_le ..).trans_lt (by decide))]
  refine ⟨out,call,atIndex 1 (by decide),atIndex 15 (by decide),atIndex 16 (by decide),?_⟩
  intro changed
  obtain ⟨x,hit,val⟩ := full 1 (by decide)
  obtain ⟨y,hit',val'⟩ := changed 1 (by decide)
  rw [hit] at hit'
  cases hit'
  exact absurd (val.symm.trans val') (by decide)

/-- At the first out-of-range prefix, the wrapping result would be zero.
A wrapped zero cannot supply the checked success used in the loop proof. -/
theorem overflow_control :
    Std.U32.wrapping_add 4294967295#u32 1#u32 = 0#u32 ∧
      ∀ z : Std.U32, 4294967295#u32 + 1#u32 ≠ ok z := by
  refine ⟨rfl,?_⟩
  intro z success
  have h := UScalar.add_equiv 4294967295#u32 1#u32
  rw [success] at h
  exact absurd h.1 (by decide)

#print axioms overflow_control
#print axioms offsets
#print axioms offsets_control
end LinkReference.Scatter
