import BaldElfRelr.Funs
import RelrCodec

/-! The inner Rust iterator clears the lowest set bit. Relate each
iteration to the specification's left-to-right scan of individual bits. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Reader

abbrev Places := alloc.vec.Vec Std.U64
abbrev values (v : Places) := v.val.map UScalar.val

private theorem first (n base x k : Nat) (fit : x < 2^n)
    (set : x.testBit k = true) (lower : ∀ i < k, x.testBit i = false) :
    k < n ∧ expand 8 n base x =
      (base + 8*k) :: expand 8 n base (x &&& (x - 1)) := by
  induction n generalizing base x k with
  | zero => simp at fit; simp [fit] at set
  | succ n ih =>
    have pos : 0 < x := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at set
    have clear : (x &&& (x-1)) % 2 ≠ 1 := by
      rw [Ne, Nat.and_mod_two_eq_one]
      omega
    rw [Nat.pow_succ] at fit
    rw [expand, expand, ite_eq_right clear, Nat.and_div_two]
    cases k with
    | zero =>
      simp only [Nat.testBit_zero, decide_eq_true_eq] at set
      rw [ite_eq_left set, show (x-1)/2 = x/2 by omega, Nat.and_self]
      simp
    | succ k =>
      have odd := lower 0 (by omega)
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at odd
      rw [Nat.testBit_succ] at set
      obtain ⟨lt, eq⟩ := ih (base+8) (x/2) k (by omega) set
        (fun i hi => by rw [← Nat.testBit_succ]; exact lower _ (by omega))
      rw [ite_eq_right odd, show (x-1)/2 = x/2 - 1 by omega, eq]
      exact ⟨by omega, by congr 1; omega⟩

private theorem u64Size : UScalar.size .U64 = 2^64 := by rw [UScalar.size_def]; rfl

private theorem product (x y : Std.U64) (bound : x.val * y.val < 2^64) :
    (x * y : Result Std.U64) = ok (Std.U64.wrapping_mul x y) := by
  change UScalar.tryMk .U64 (x.val * y.val) = _
  have good : UScalar.check_bounds .U64 (x.val * y.val) :=
    (UScalar.check_bounds_eq_inBounds _ _).mpr bound
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left good]
  change ok _ = _
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, Std.U64.wrapping_mul_val_eq, u64Size, Nat.mod_eq_of_lt bound]

private theorem sum (x y : Std.U64) (bound : x.val + y.val < 2^64) :
    (x + y : Result Std.U64) = ok (Std.U64.wrapping_add x y) := by
  change UScalar.tryMk .U64 (x.val + y.val) = _
  have good : UScalar.check_bounds .U64 (x.val + y.val) :=
    (UScalar.check_bounds_eq_inBounds _ _).mpr bound
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left good]
  change ok _ = _
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, Std.U64.wrapping_add_val_eq, u64Size, Nat.mod_eq_of_lt bound]

private theorem next (base bits : Std.U64) (n : Nat) (width : n ≤ 63)
    (room : base.val + 8*n < 2^64) (fit : bits.val < 2^n) (nz : bits ≠ 0#u64) :
    ∃ x rest : Std.U64,
      decode.Bitmap.Insts.CoreIterTraitsIteratorIteratorU64.next ⟨base, bits⟩ =
        ok (some x, ⟨base, rest⟩) ∧
      rest.val < 2^n ∧
      expand 8 n base.val bits.val = x.val :: expand 8 n base.val rest.val := by
  have ne : bits.bv ≠ 0#64 := fun h => nz (UScalar.eq_of_val_eq (congrArg BitVec.toNat h))
  have pos : 0 < bits.val := by
    by_contra! h
    exact nz (UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero h))
  let k := bits.bv.ctz.toNat
  have set : bits.val.testBit k = true := by
    rw [UScalar.val, BitVec.testBit_toNat]
    exact BitVec.getLsbD_true_ctz_of_ne_zero ne
  have lower : ∀ i < k, bits.val.testBit i = false := by
    intro i hi
    rw [UScalar.val, BitVec.testBit_toNat]
    exact BitVec.getLsbD_false_of_lt_ctz hi
  obtain ⟨lt, head⟩ := first n base.val bits.val k fit set lower
  let slot := core.convert.num.FromU64U32.from (core.num.U64.trailing_zeros bits)
  have sv : slot.val = k := by
    change (((bits.bv.ctz.setWidth 32).setWidth 64).toNat) = k
    rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    · change k < 2^32; omega
  let delta := Std.U64.wrapping_mul 8#u64 slot
  let addr := Std.U64.wrapping_add base delta
  let prev := Std.U64.wrapping_sub bits 1#u64
  let rest := bits &&& prev
  have mul : (8#u64).val * slot.val < 2^64 := by simp [sv]; omega
  have dv : delta.val = 8*k := by
    unfold delta
    rw [Std.U64.wrapping_mul_val_eq, u64Size, Nat.mod_eq_of_lt mul]
    simp [sv]
  have add : base.val + delta.val < 2^64 := by omega
  have av : addr.val = base.val + 8*k := by
    unfold addr
    rw [Std.U64.wrapping_add_val_eq, u64Size, Nat.mod_eq_of_lt add, dv]
  have pv : prev.val = bits.val - 1 := by
    have b : bits.val < 2^64 := UScalar.hmax bits
    unfold prev
    rw [Std.U64.wrapping_sub_val_eq, u64Size, show (1#u64).val = 1 by simp,
      show bits.val + (2^64 - 1) = bits.val - 1 + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have sub : (bits - 1#u64 : Result Std.U64) = ok prev := by
    change UScalar.sub bits 1#u64 = _
    rw [UScalar.sub, ite_eq_right (by simpa using Nat.not_lt_of_ge pos)]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [pv]
    change (BitVec.ofNat 64 (bits.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : bits.val < 2^64 := UScalar.hmax bits; omega)]
  have rv : rest.val = bits.val &&& (bits.val - 1) := by
    change (bits.bv &&& prev.bv).toNat = _
    rw [BitVec.toNat_and, ← pv]; rfl
  refine ⟨addr, rest, ?_, by rw [rv]; exact Nat.lt_of_le_of_lt Nat.and_le_left fit, by rw [rv, av, head]⟩
  have mult := product 8#u64 slot mul
  have plus := sum base delta add
  unfold addr rest delta prev slot at *
  simp [*, decode.Bitmap.Insts.CoreIterTraitsIteratorIteratorU64.next, lift]

theorem push (out : Places) (x : Std.U64) (room : out.val.length < Std.Usize.max) :
    ∃ v, out.push x = ok v ∧ v.val = out.val ++ [x] := by
  have h : out.val.length + 1 ≤ Std.Usize.max := room
  simp [alloc.vec.Vec.push, h]

/-- Only an attempt to exceed the model's largest vector can interrupt
expansion. This also covers the final empty iteration. -/
theorem bitmapLoop (base bits : Std.U64) (out : Places) (n : Nat) (width : n ≤ 63)
    (room : base.val + 8*n < 2^64) (fit : bits.val < 2^n) :
    let xs := values out ++ expand 8 n base.val bits.val
    let run := decode.decode_loop0_loop0 ⟨base, bits⟩ out
    (∃ v, run = ok v ∧ values v = xs) ∨
      (run = fail .maximumSizeExceeded ∧ Std.Usize.max < xs.length) := by
  dsimp only
  by_cases empty : bits = 0#u64
  · subst bits
    left
    refine ⟨out, ?_, by simp⟩
    unfold decode.decode_loop0_loop0
    rw [loop.eq_1]
    simp [decode.decode_loop0_loop0.body, decode.Bitmap.Insts.CoreIterTraitsIteratorIteratorU64.next]
  obtain ⟨x, rest, step, small, head⟩ := next base bits n width room fit empty
  rw [head]
  by_cases cap : out.val.length < Std.Usize.max
  · obtain ⟨more, store, added⟩ := push out x cap
    have progress : decode.decode_loop0_loop0 ⟨base, bits⟩ out =
        decode.decode_loop0_loop0 ⟨base, rest⟩ more := by
      unfold decode.decode_loop0_loop0
      rw [loop.eq_1]
      simp [decode.decode_loop0_loop0.body, step, store]
    rw [progress]
    simpa [values, added] using bitmapLoop base rest more n width room small
  · have full : out.push x = fail .maximumSizeExceeded := by
      have large : ¬ out.val.length + 1 ≤ Std.U32.max := by scalar_tac
      simp [alloc.vec.Vec.push, large, show ¬ out.val.length + 1 ≤ Std.Usize.max by omega]
    right
    refine ⟨?_, by simp [values]; omega⟩
    unfold decode.decode_loop0_loop0
    rw [loop.eq_1]
    simp [decode.decode_loop0_loop0.body, step, full]
termination_by (expand 8 n base.val bits.val).length
decreasing_by rw [head]; simp

end Relr.Extracted.Reader
