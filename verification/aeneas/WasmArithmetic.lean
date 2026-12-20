import WasmMask

/-! Both the stack and the incremental data cursor use checked addition
of a mask followed by clearing its low bits. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Room

theorem result {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem sum (x y : Std.U64) :
    (Std.U64.checked_add x y = none ∧ 2^64 ≤ x.val + y.val) ∨
    ∃ z, Std.U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have spec := Std.U64.checked_add_bv_spec x y
  cases h : Std.U64.checked_add x y with
  | none =>
    rw [h] at spec
    exact .inl ⟨rfl,by scalar_tac⟩
  | some z =>
    rw [h] at spec
    exact .inr ⟨z,rfl,spec.2.1⟩

theorem difference (x y : Std.U64) :
    (Std.U64.checked_sub x y = none ∧ x.val < y.val) ∨
    ∃ z, Std.U64.checked_sub x y = some z ∧ y.val + z.val = x.val := by
  have spec := Std.U64.checked_sub_bv_spec x y
  cases h : Std.U64.checked_sub x y with
  | none =>
    rw [h] at spec
    exact .inl ⟨rfl,spec⟩
  | some z =>
    rw [h] at spec
    obtain ⟨le,eq,_⟩ := spec
    exact .inr ⟨z,rfl,by omega⟩

theorem alignment (x d : Std.U64) (k : Nat) (size : d.val = 2^k) (width : k < 64) :
    ∃ mask : Std.U64, d - 1#u64 = ok mask ∧
      ((Std.U64.checked_add x mask = none ∧ 2^64 ≤ aligned x.val k) ∨
        ∃ z, Std.U64.checked_add x mask = some z ∧ (z &&& ~~~mask).val = aligned x.val k) := by
  have positive : 0 < 2^k := by positivity
  obtain ⟨mask,sub,maskEq,_⟩ :=
    result (Std.U64.sub_spec (x := d) (y := 1#u64) (by simp [size]))
  have cover : mask.val = 2^k - 1 := by simpa [size] using maskEq
  refine ⟨mask,sub,?_⟩
  rcases sum x mask with ⟨e,over⟩ | ⟨z,e,eq⟩
  · exact .inl ⟨e,overflowAlign _ _ width.le (by rwa [cover] at over)⟩
  refine .inr ⟨z,e,?_⟩
  rw [masked z _ k cover,eq,cover,aligned,UScalar.roundUp]
  rw [show x.val + (2^k - 1) = x.val + 2^k - 1 by omega]

theorem power (d : Std.U64) (k : Nat) (size : d.val = 2^k) :
    core.num.U64.is_power_of_two d = ok true := by
  have yes : d.val.isPowerOfTwo := ⟨k,size⟩
  simp [core.num.U64.is_power_of_two,UScalar.is_power_of_two,yes]

theorem sixteen : Std.U64.checked_shl 1#u64 4#u32 = some 16#u64 := by
  rcases shifted 4#u32 with ⟨_,over⟩ | ⟨d,h,eq,_⟩
  · contradiction
  rw [h,show d = 16#u64 from UScalar.eq_of_val_eq eq]

theorem multiple (x : Std.U64) :
    core.num.U64.is_multiple_of x 16#u64 = ok (decide (x.val % 16 = 0)) := by
  obtain ⟨r,h,eq⟩ := result (core.num.U64.is_multiple_of.spec x 16#u64)
  rw [h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,eq]
  rfl

#print axioms alignment
end Wasm.Room
