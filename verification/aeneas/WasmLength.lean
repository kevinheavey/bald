import WasmCursor

/-! X83. Refine the actual loop, including tenth-digit overflow, end of
input and padding. No bound on the image length or initial cursor. -/
open Aeneas Aeneas.Std Result names
namespace Wasm.Room

private theorem tooWide (b : Std.U8) (xs : List Std.U8) (v : Nat) (large : 1 < b.val) :
    (digits 1 (b::xs)).1 = 1 ∧ extend v 63 (digits 1 (b::xs)).2 = none := by
  rw [digits]
  split
  · have excess : ¬ v + b.val * 2^63 < 2^64 := by omega
    simp only [extend,fit,Option.map_some,Option.filter_some,decide_eq_false excess,ite_false,
      Bool.false_eq_true,and_self]
  · simp [digits,extend,fit]

theorem decode (bytes : Bytes) (fuel : Nat) (xs : List Std.U8)
    (i : Std.Usize) (v : Std.U64) (k : Std.I32)
    (rest : bytes.val.drop i.val = xs) (lo : 0 ≤ k.val) (hi : k.val < 64)
    (remaining : k.val + 7 * (fuel : Int) = 70) (room : v.val < 2^k.toNat) :
    uleb_loop bytes i v k ⦃ r =>
      r.1.map UScalar.val = extend v.val k.toNat (digits fuel xs).2 ∧
      r.2.val = i.val + (digits fuel xs).1 ⦄ := by
  unfold uleb_loop
  induction fuel generalizing xs i v k with
  | zero => omega
  | succ fuel ih =>
    rw [loop.eq_def]
    cases xs with
    | nil =>
      have miss : load bytes i = ok none := by
        change ok bytes.val[i.val]? = _
        rw [← List.head?_drop,rest]
        rfl
      unfold load at miss
      simp [uleb_loop.body,miss,core.option.Try.branch,core.option.FromResidual.from_residual,
        digits,extend,fit]
    | cons b xs =>
      obtain ⟨readByte,j,next,moved,tail⟩ := fetch bytes i b xs rest
      by_cases excess : k.val = 63 ∧ 1 < b.val
      · obtain ⟨last,large⟩ := excess
        have f : fuel = 0 := by omega
        have eq : k = 63#i32 := IScalar.eq_of_val_eq last
        subst fuel k
        obtain ⟨a,c⟩ := tooWide b xs v.val large
        have h := overflow bytes i j v b readByte next large
        simp only [h,bind_ok,WP.spec_ok,Option.map_none,moved,a]
        simpa using c.symm
      have safe : k.val ≤ 56 ∨ (k.val = 63 ∧ b.val ≤ 1) := by omega
      by_cases stop : b.val < 128
      · obtain ⟨w,h,eq⟩ := lastByte bytes i j v b k readByte next lo safe room stop
        have fit64 : v.val + b.val * 2^k.toNat < 2^64 := eq ▸ w.bv.isLt
        simp only [h,bind_ok,WP.spec_ok,digits,ite_eq_left stop,extend,fit,Option.map_some,
          Option.filter_some,decide_eq_true fit64,ite_true,eq,moved,and_self]
      have low : k.val ≤ 56 := by omega
      obtain ⟨w,q,h,eq,shift,bound⟩ := moreBytes bytes i j v b k readByte next lo low room stop
      specialize ih xs j w q tail (by omega) (by omega) (by omega) bound
      have shifted : q.toNat = k.toNat + 7 := by simp; omega
      apply WP.spec_mono (by simpa only [h,bind_ok] using ih :
        _ ⦃ r => r.1.map UScalar.val = extend w.val q.toNat (digits fuel xs).2 ∧
          r.2.val = j.val + (digits fuel xs).1 ⦄)
      intro r answer
      rw [digits,ite_eq_right stop]
      simp only [extend_step,← eq,← shifted]
      exact ⟨answer.1, by rw [answer.2,moved,Nat.add_assoc]⟩

theorem lengthField (bytes : Bytes) (i : Std.Usize) :
    uleb bytes i ⦃ r =>
      r.1.map UScalar.val = fit (digits 10 (bytes.val.drop i.val)).2 ∧
      r.2.val = i.val + (digits 10 (bytes.val.drop i.val)).1 ⦄ := by
  apply WP.spec_mono (decode bytes 10 _ i 0#u64 0#i32 rfl (by decide) (by decide) (by decide) (by decide))
  intro r answer
  simpa [extend] using answer

#print axioms lengthField
end Wasm.Room
