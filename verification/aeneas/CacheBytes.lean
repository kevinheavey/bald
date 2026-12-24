import CacheWrites

/-! Steps that the proofs of the cache's tables share: bytes at a place, checked sums, and runs that gave a value. -/
open Aeneas Aeneas.Std Result
namespace CacheBytes
open CacheImage CacheFields CacheWrites
set_option linter.unusedSimpArgs false

/-! ### Bytes at a place -/

/-- `d` has the bytes `x` at `p`. -/
def At (d : Bytes) (p : Nat) (x : Bytes) : Prop := part d p x.length = x ∧ p + x.length ≤ d.length

theorem at_append {d : Bytes} {p : Nat} {x y : Bytes} : At d p (x ++ y) ↔ At d p x ∧ At d (p + x.length) y := by
  unfold At
  rw [List.length_append,← part_join]
  constructor
  · rintro ⟨same,room⟩
    obtain ⟨a,b⟩ := List.append_inj same (part_length _ _ _ (by omega))
    exact ⟨⟨a,by omega⟩,b,by omega⟩
  · rintro ⟨⟨a,_⟩,b,room⟩
    exact ⟨by rw [a,b],by omega⟩

theorem at_get {d : Bytes} {p : Nat} {x : Bytes} (h : At d p x) {j : Nat} (lt : j < x.length) : d[p + j]? = x[j]? := by
  conv => rhs; rw [← h.1]
  rw [part,Stub.field,List.getElem?_take,ite_eq_left lt,List.getElem?_drop]

theorem put_at (d : Bytes) (k : Nat) (x : Bytes) (room : k + x.length ≤ d.length) : At (put d k x) k x := ⟨part_self d k x room,by rw [put_length]; exact room⟩

/-- `e` is `d` but for the bytes at the places `P`. -/
def Only (P : Nat → Prop) (d e : Bytes) : Prop := e.length = d.length ∧ ∀ i, ¬ P i → e[i]? = d[i]?

theorem Only.refl (P : Nat → Prop) (d : Bytes) : Only P d d := ⟨rfl,fun _ _ => rfl⟩

theorem Only.trans {P : Nat → Prop} {c d e : Bytes} (x : Only P c d) (y : Only P d e) : Only P c e :=
  ⟨y.1.trans x.1,fun i no => (y.2 i no).trans (x.2 i no)⟩

theorem Only.more {P Q : Nat → Prop} {d e : Bytes} (x : Only P d e) (sub : ∀ i, P i → Q i) : Only Q d e := ⟨x.1,fun i no => x.2 i fun p => no (sub i p)⟩

theorem Only.at {P : Nat → Prop} {d e : Bytes} (x : Only P d e) {p : Nat} {b : Bytes} (h : At d p b) (apart : ∀ i, p ≤ i → i < p + b.length → ¬ P i) : At e p b := by
  refine ⟨?_,by rw [x.1]; exact h.2⟩
  conv => rhs; rw [← h.1]
  apply List.ext_getElem?
  intro i
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
  split
  · exact x.2 _ (apart _ (by omega) (by omega))
  · rfl

theorem put_only (d : Bytes) (k : Nat) (x : Bytes) (room : k + x.length ≤ d.length) : Only (fun i => k ≤ i ∧ i < k + x.length) d (put d k x) := by
  refine ⟨put_length _ _ _,fun i no => ?_⟩
  rw [put_get d k x room i,ite_eq_right no]

theorem as_slice {n : Std.Usize} (a : Std.Array Std.U8 n) : (Std.Array.to_slice a).val = a.val := by simp [Std.Array.to_slice]

/-! ### Numbers -/

/-- The next multiple of eight. -/
def up (n : Nat) : Nat := (n + 7) / 8 * 8

theorem up_le (n : Nat) : n ≤ up n := by unfold up; omega

theorem add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) : ∃ m, Std.Usize.checked_add a b = some m ∧ m.val = a.val + b.val := by
  have sum := Std.Usize.checked_add_bv_spec a b
  cases e : Std.Usize.checked_add a b with
  | none => rw [e] at sum; have : Std.Usize.max < a.val + b.val := sum; omega
  | some m => rw [e] at sum; exact ⟨m,rfl,sum.2.1⟩

theorem sum_exact {a b c : Std.Usize} (h : Std.Usize.checked_add a b = some c) : c.val = a.val + b.val := by
  have spec := Std.Usize.checked_add_bv_spec a b
  rw [h] at spec; exact spec.2.1

theorem product_exact {a b c : Std.Usize} (h : Std.Usize.checked_mul a b = some c) : c.val = a.val * b.val := by
  have spec := Std.Usize.checked_mul_bv_spec a b
  rw [h] at spec; exact spec.2.1

theorem next_exact {a c : Std.Usize} (h : Std.Usize.checked_next_multiple_of a 8#usize = some c) : c.val = up a.val := by
  have spec := UScalar.checked_next_multiple_of_spec a 8#usize
  have h : UScalar.checked_next_multiple_of a 8#usize = some c := h
  rw [h] at spec
  exact spec.2.trans (by simp [UScalar.roundUp,up,Nat.mul_comm])

theorem up_ok (k : Std.Usize) (room : up k.val ≤ Std.Usize.max) : ∃ n, Std.Usize.checked_next_multiple_of k 8#usize = some n ∧ n.val = up k.val := by
  have spec := UScalar.checked_next_multiple_of_spec k 8#usize
  have same : UScalar.roundUp k.val (8#usize : Std.Usize).val = up k.val := by simp [UScalar.roundUp,up,Nat.mul_comm]
  rw [same] at spec
  cases e : UScalar.checked_next_multiple_of k 8#usize with
  | none =>
    rw [e] at spec
    rcases spec with spec | spec
    · simp at spec
    · have : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits]
      omega
  | some n =>
    rw [e] at spec
    exact ⟨n,e,spec.2⟩

theorem fat {v : Std.Usize} (h : ¬ v.val ≤ Std.U32.max) : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok (.Err ()) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar]
  rw [ite_eq_right (show ¬ v.val ≤ UScalar.max .U32 by scalar_tac)]

/-! ### Slices -/

theorem range_get (s : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some t) ∧ t.val = part s.val a.val (b.val - a.val) := by
  obtain ⟨o,run,spec⟩ := get_exact s a b
  rw [ite_eq_left ⟨order,room⟩] at spec
  obtain ⟨t,rfl,tv⟩ := spec
  exact ⟨t,run,tv⟩

theorem get_to {T : Type} (s : Slice T) (n : Std.Usize) (i : n ≤ s.length) :
    ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨n⟩ = ok (some r) ∧ r.val = s.val.take n.val := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,i,ite_true]
  exact ⟨_,rfl,by simp [List.slice]⟩

/-! ### Runs -/

/-- One more round of a loop. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_1,h]; simp only [bind_ok,bind_tc_ok]

theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

/-- A run that gave a value went through each `?` with one. -/
theorem went {α β : Type} {o : Option α} {K : core.ops.control_flow.ControlFlow (Option Never) α → Result (Option β)} {y : β}
    (run : (core.option.Try.branch o >>= K) = ok (some y)) (stop : K (.Break none) = ok none) : ∃ v, o = some v ∧ K (.Continue v) = ok (some y) := by
  cases o with
  | none => rw [none_try,bind_tc_ok,stop] at run; simp at run
  | some v => exact ⟨v,rfl,by rwa [some_try,bind_tc_ok] at run⟩

theorem was {α β : Type} {x : Result (Option α)} {K : core.ops.control_flow.ControlFlow (Option Never) α → Result (Option β)} {y : β}
    (run : (x >>= fun o => core.option.Try.branch o >>= K) = ok (some y)) (stop : K (.Break none) = ok none) : ∃ v, x = ok (some v) ∧ K (.Continue v) = ok (some y) := by
  obtain ⟨o,here,run⟩ := bound run
  obtain ⟨v,rfl,there⟩ := went (o := o) run stop
  exact ⟨v,here,there⟩

end CacheBytes
