import MergeOrder
import LoopEnds

/-! That the small steps of the merge functions return. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core

/-- This computation returns. -/
def Returns {α : Type} (m : Result α) : Prop := ∃ x, m = ok x

/-- A step that returns, with the equation that `Gives` lemmas read. -/
theorem Returns.step {α β : Type} {m : Result α} {f : α → Result β} {post : β → Prop} (r : Returns m)
    (h : ∀ x, m = ok x → Ends (f x) post) : Ends (m >>= f) post := by
  obtain ⟨x,run⟩ := r
  exact Ends.step (mid := fun y => m = ok y) ⟨x,run,run⟩ h

theorem Returns.of {α : Type} {m : Result α} {p : α → Prop} (h : Ends m p) : Returns m := ⟨h.choose,h.choose_spec.1⟩

theorem Returns.ends {α : Type} {m : Result α} {p : α → Prop} (r : Returns m) (g : Gives m p) : Ends m p :=
  g.ends (r.imp fun _ h => ⟨h,trivial⟩)

theorem _root_.PartialLoop.Ends.gives' {α : Type} {m : Result α} {p : α → Prop} (h : Ends m p) : Gives m p := by
  intro x ran
  obtain ⟨y,run,hy⟩ := h
  obtain rfl : y = x := by simpa [run] using ran
  exact hy

theorem read_slice {T : Type} {v : Slice T} {i : Std.Usize} (lt : i.val < v.val.length) : Returns (Slice.index_usize v i) :=
  ⟨v.val[i.val],by simp [Slice.index_usize,lt]⟩

theorem read_array {T : Type} {n : Std.Usize} {v : Array T n} {i : Std.Usize} (lt : i.val < v.val.length) : Returns (Array.index_usize v i) :=
  ⟨v.val[i.val],by simp only [Array.index_usize]; rw [show v[i]? = some v.val[i.val] from List.getElem?_eq_getElem lt]⟩

theorem write_slice {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (lt : i.val < v.val.length) : Returns (Slice.update v i x) := by
  unfold Returns
  simp only [Slice.update]
  rw [show v.val[i.val]? = some v.val[i.val] from List.getElem?_eq_getElem lt]
  exact ⟨_,rfl⟩

theorem write_array {T : Type} {n : Std.Usize} {v : Array T n} {i : Std.Usize} {x : T} (lt : i.val < v.val.length) : Returns (Array.update v i x) := by
  unfold Returns
  simp only [Array.update]
  rw [show v[i]? = some v.val[i.val] from List.getElem?_eq_getElem lt]
  exact ⟨_,rfl⟩

theorem push_returns {T : Type} {v : alloc.vec.Vec T} {x : T} (lt : v.val.length < Std.Usize.max) : Returns (alloc.vec.Vec.push v x) := by
  obtain ⟨w,run,_⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by omega))
  exact ⟨w,run⟩

theorem element_returns {T : Type} (it : core.slice.iter.Iter T) : Returns (core.slice.iter.IteratorSliceIter.next it) := by
  unfold Returns core.slice.iter.IteratorSliceIter.next
  split <;> exact ⟨_,rfl⟩

theorem element_mut_returns {T : Type} [Inhabited T] (it : core.slice.iter.IterMut T) : Returns (core.slice.iter.IteratorIterMut.next it) := by
  obtain ⟨y,run,_⟩ := Straight.result (core.slice.iter.IteratorIterMut.next.spec it)
  exact ⟨y,run⟩

theorem range_returns (r : core.ops.range.Range Std.Usize) : Returns (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) := by
  obtain ⟨y,run,_⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_spec r)
  exact ⟨y,run⟩

theorem shard_returns (shards : Std.Usize) (h : Std.U64) (some_ : 0 < shards.val) : Returns (shard_of shards h) := by
  unfold shard_of
  obtain ⟨m,run,wraps,less⟩ := Straight.minusSize shards 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  have small32 : 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 := ⟨by decide,by decide⟩
  simp only [run,wraps,lift,bind_ok,Straight.shr h 32#i32 small32,Straight.shrU64 h 32#i32 small32]
  exact ⟨_,rfl⟩

theorem entry_returns (sh : Std.Usize) (len : Std.U32) : Returns (order_entry sh len) := by
  unfold order_entry
  simp only [order_long,bits,bind_ok,lift,(shl5 _).1,(shl5 _).2]
  exact ⟨_,rfl⟩

theorem identity_returns (h2 : Std.U64) (len : Std.U32) : Returns (FragScan.identity h2 len) := by
  unfold FragScan.identity
  simp only [order_long,bind_ok,lift]
  exact ⟨_,rfl⟩

theorem new_returns (h h2 : Std.U64) (a len : Std.U32) : Returns (FragScan.new h h2 a len) := by
  unfold FragScan.new
  obtain ⟨x,run⟩ := identity_returns h2 len
  simp only [run,bind_ok]
  exact ⟨_,rfl⟩

theorem returns_imp {α : Type} {m : Result α} {p : α → Prop} (h : ∃ x, m = ok x ∧ p x) (_ : ∀ x, m = ok x ∧ p x → m = ok x) : Returns m :=
  ⟨h.choose,h.choose_spec.1⟩

variable {σ : Type} [Foreign σ]

/-- The two hashes of any bytes are found. -/
def Hashable : Prop := (∀ s, Returns (merge_hash s)) ∧ ∀ s, Returns (merge_hash2 s)

end bald_layout_bin_merge_dedup
