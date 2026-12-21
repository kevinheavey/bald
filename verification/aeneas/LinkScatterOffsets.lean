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
    change (do
      let first ← Slice.index_usize out i
      let len ← Slice.index_usize (Std.Array.to_slice (counts shard xs)) i
      let last ← first + len
      let k ← i + 1#usize
      let v ← Slice.update out k last
      ok (cont ((⟨j,16#usize⟩ : core.ops.range.Range Std.Usize),v) : ControlFlow _ (Slice Std.U32))) = _
    rw [read (inv.2 _ le_rfl),bind_tc_ok,read count,bind_tc_ok,sum,bind_tc_ok,inc,bind_tc_ok,
      Keys.changed _ _ _ room,bind_tc_ok]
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

end LinkReference.Scatter
