import Straight

/-! Loops over slices, and the bytes of records in a part of a file. -/
open Aeneas Aeneas.Std Result
namespace FileParts
set_option linter.unusedSimpArgs false

/-- What a step returns meets what the rest needs. -/
theorem follow {α β : Type} {m : Result α} {f : α → Result β} {P : β → Prop} (Q : α → Prop) (one : ∃ x, m = ok x ∧ Q x)
    (rest : ∀ x, Q x → ∃ y, f x = ok y ∧ P y) : ∃ y, Std.bind m f = ok y ∧ P y := by
  obtain ⟨x,run,q⟩ := one
  rw [run,bind_ok]
  exact rest x q

/-! ## Loops over slices -/

/-- A loop over a slice keeps an invariant that each step keeps. -/
theorem sweep {T α β γ : Type} (xs : Slice T) (body : α → Result (ControlFlow α γ))
    (state : core.slice.iter.Iter T → β → α) (I : Nat → β → Prop) (Q : γ → Prop)
    (step : ∀ k x b, xs.val[k]? = some x → I k b →
      (∃ b', body (state ⟨xs,k⟩ b) = ok (.cont (state ⟨xs,k+1⟩ b')) ∧ I (k+1) b') ∨
        ∃ c, body (state ⟨xs,k⟩ b) = ok (.done c) ∧ Q c)
    (stop : ∀ b, I xs.val.length b → ∃ c, body (state ⟨xs,xs.val.length⟩ b) = ok (.done c) ∧ Q c) :
    ∀ b, I 0 b → ∃ c, loop body (state ⟨xs,0⟩ b) = ok c ∧ Q c := by
  have all : ∀ n k b, xs.val.length - k = n → k ≤ xs.val.length → I k b →
      ∃ c, loop body (state ⟨xs,k⟩ b) = ok c ∧ Q c := by
    intro n
    induction n with
    | zero =>
      intro k b h le i
      obtain rfl : k = xs.val.length := by omega
      obtain ⟨c,run,q⟩ := stop b i
      exact ⟨c,by rw [loop.eq_def]; simp only [run,bind_ok],q⟩
    | succ n ih =>
      intro k b h le i
      have lt : k < xs.val.length := by omega
      rcases step k _ b (List.getElem?_eq_getElem lt) i with ⟨b',run,i'⟩ | ⟨c,run,q⟩
      · obtain ⟨c,rest,q⟩ := ih (k+1) b' (by omega) (by omega) i'
        exact ⟨c,by rw [loop.eq_def]; simp only [run,bind_ok]; exact rest,q⟩
      · exact ⟨c,by rw [loop.eq_def]; simp only [run,bind_ok],q⟩
  exact fun b i => all _ 0 b rfl (Nat.zero_le _) i

theorem next_some {T : Type} {xs : Slice T} {k : Nat} {x : T} (h : xs.val[k]? = some x) :
    core.slice.iter.IteratorSliceIter.next ⟨xs,k⟩ = ok (some x,⟨xs,k+1⟩) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  simp [core.slice.iter.IteratorSliceIter.next,lt]
  exact is

theorem next_none {T : Type} (xs : Slice T) :
    core.slice.iter.IteratorSliceIter.next ⟨xs,xs.val.length⟩ = ok (none,⟨xs,xs.val.length⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next]

theorem iter {T : Type} (xs : Slice T) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter xs = ok ⟨xs,0⟩ := rfl

theorem saturates (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) :
    (core.num.U64.saturating_add x y).val = x.val + y.val := by
  change (BitVec.ofNat 64 (Min.min (UScalar.max .U64) (x.val + y.val))).toNat = _
  have : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max,U64.max_eq]
  rw [BitVec.toNat_ofNat,this,Nat.min_eq_right (by omega),Nat.mod_eq_of_lt h]

theorem length64 {T : Type} (s : Slice T) : s.val.length < 2 ^ 64 := by
  have low := (Slice.len s).hBounds
  rw [Slice.len_val] at low
  refine Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) ?_)
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]

theorem size64 (s : Slice Std.U8) : (UScalar.cast .U64 (Slice.len s)).val = s.val.length := by
  rw [UScalar.cast_val_eq,Slice.len_val]
  exact Nat.mod_eq_of_lt (length64 s)

/-! ## Bytes -/

/-- The little-endian bytes of a field. -/
def little (n v : Nat) : List Std.U8 := (List.range n).map fun i => (⟨BitVec.ofNat 8 (v / 256 ^ i)⟩ : Std.U8)

theorem little_length (n v : Nat) : (little n v).length = n := by simp [little]

theorem copied (s t : Slice Std.U8) (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = ok t := by
  unfold core.slice.Slice.copy_from_slice
  rw [ite_eq_left]
  exact UScalar.eq_of_val_eq (by simpa using h)

/-- The first bytes of a slice, and what comes back when they change. -/
theorem front (out : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ out.val.length) : ∃ s back,
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out ⟨n⟩ = ok (some s,back) ∧
      s.val = out.val.take n.val ∧ ∀ t : Slice Std.U8, t.val.length = n.val → (back (some t)).val = t.val ++ out.val.drop n.val := by
  have h' : n ≤ out.length := by scalar_tac
  refine ⟨_,_,by simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,h',ite_true]; rfl,by simp [List.slice],?_⟩
  intro t size
  have size' : t.length = n := by scalar_tac
  simp only [size',_root_.dite_true]
  simp [List.setSlice!]
  rw [Nat.min_eq_left (by omega),List.take_length,size]

/-- The bytes at a place in a slice, and what comes back when they change. -/
theorem middle (out : Slice Std.U8) (a b : Std.Usize) (le : a.val ≤ b.val) (h : b.val ≤ out.val.length) : ∃ s back,
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out ⟨a,b⟩ = ok (some s,back) ∧
      s.val.length = b.val - a.val ∧ ∀ t : Slice Std.U8, t.val.length = b.val - a.val →
        (back (some t)).val = out.val.take a.val ++ t.val ++ out.val.drop b.val := by
  have h' : (a ≤ b ∧ b ≤ out.length) := by constructor <;> scalar_tac
  refine ⟨_,_,by simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut,h',and_self,ite_true]; rfl,by simp [List.slice]; omega,?_⟩
  intro t size
  have size' : t.length = b - a := by scalar_tac
  simp only [size',_root_.dite_true]
  simp [List.setSlice!]
  rw [Nat.min_eq_left (by omega),List.take_length,size,Nat.add_sub_cancel' le]

end FileParts
