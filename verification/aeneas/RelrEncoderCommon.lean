import BaldElfRelr.Funs
import RelrScan

/-! Arithmetic and progress shared by the ordinary and authenticated RELR encoders. -/
open Aeneas Aeneas.Std Result
namespace Relr.Extracted.Encoder

abbrev inc (i : Std.Usize) := Std.Usize.wrapping_add i 1#usize

theorem incVal (s : Slice Std.U64) (i : Std.Usize) (h : i.val < s.val.length) :
    (inc i).val = i.val + 1 := by
  have bound : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
  rw [inc, Std.Usize.wrapping_add_val_eq, show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt (by omega)]

theorem checkedInc (i : Std.Usize) (hi : i.val + 1 < UScalar.size .Usize) :
    (i + 1#usize : Result Std.Usize) = ok (Std.Usize.wrapping_add i 1#usize) := by
  change UScalar.tryMk .Usize (i.val + (1#usize).val) = _
  have good : UScalar.check_bounds .Usize (i.val + (1#usize).val) := by
    apply (UScalar.check_bounds_eq_inBounds _ _).mpr
    rw [show (1#usize).val = 1 by simp]
    rw [UScalar.size_def] at hi
    exact hi
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left good]
  change ok _ = _
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, Std.Usize.wrapping_add_val_eq,
    show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt hi]

theorem pushWord (out : alloc.vec.Vec Std.U64) (x : Std.U64) (room : out.val.length < Std.Usize.max) :
    ∃ v, out.push x = ok v ∧ v.val = out.val ++ [x] := by
  have h : out.val.length + 1 ≤ Std.Usize.max := room
  simp [alloc.vec.Vec.push, h]

theorem bitmapValue (m : Std.U64) (small : m.val < 2^63) :
    (Std.U64.wrapping_shl m 1#u32 ||| 1#u64).val = 2*m.val+1 := by
  change ((Std.U64.wrapping_shl m 1#u32).bv ||| (1#64)).toNat = _
  rw [BitVec.toNat_or, Std.U64.wrapping_shl_bv_eq]
  change (m.val <<< 1) % 2^64 ||| 1 = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (show 2^1*m.val < 2^64 by omega)]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) m).symm

theorem evenMask (x : Std.U64) (even : x.val % 2 = 0) : x &&& 1#u64 = 0#u64 := by
  apply UScalar.eq_of_val_eq
  change (x.bv &&& (1#64)).toNat = 0
  rw [BitVec.toNat_and]
  change x.val &&& 1 = 0
  simpa using (Nat.and_two_pow_sub_one_eq_mod x.val 1).trans even

/-- Leave the top bit free for the shift that inserts the bitmap tag. -/
def PicksBits (pick : Nat → Option Nat) :=
  ∀ x b, pick x = some b → ∃ k < 63, b = 2^k

private theorem marked {pick : Nat → Option Nat} (valid : PicksBits pick) {x bit : Nat}
    (h : pick x = some bit) (m : Nat) (hm : m < 2^63) :
    m ||| bit < 2^63 ∧ m ||| bit ≠ 0 := by
  obtain ⟨k, lt, rfl⟩ := valid x bit h
  refine ⟨Nat.or_lt_two_pow hm (Nat.pow_lt_pow_of_lt (by decide) lt), ?_⟩
  intro eq
  have := congrArg (fun n : Nat => n.testBit k) eq
  simp only [Nat.testBit_or, Nat.testBit_two_pow] at this
  simp at this

theorem progress {pick : Nat → Option Nat} (valid : PicksBits pick) (m : Nat) (xs : List Nat)
    (hm : m < 2^63) :
    let r := pairScan pick m xs
    r.1 < 2^63 ∧ r.2.length ≤ xs.length ∧
      (r.1 = 0 → m = 0 ∧ r.2 = xs) ∧ (r.2.length = xs.length → r.1 = m) := by
  match xs with
  | [] => simp [pairScan]; exact hm
  | [x] =>
    cases hx : pick x with
    | none => simp [pairScan, hx]; exact hm
    | some a =>
      obtain ⟨cap, nz⟩ := marked valid hx m hm
      simp [pairScan, hx, nz]; exact cap
  | x :: y :: ys =>
    cases hx : pick x with
    | none => simp [pairScan, hx]; exact hm
    | some a =>
      obtain ⟨cap, nz⟩ := marked valid hx m hm
      cases hy : pick y with
      | none => simp [pairScan, hx, hy, nz]; exact cap
      | some b =>
        obtain ⟨small, ne⟩ := marked valid hy _ cap
        obtain ⟨bound, le, zero, _⟩ := progress valid _ ys small
        simp only [pairScan, hx, hy, List.length_cons]
        exact ⟨bound, by omega, fun h => absurd (zero h).1 ne, by omega⟩
termination_by xs.length

end Relr.Extracted.Encoder
