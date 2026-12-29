import Names
import OverflowMode
import WasmDigits

/-! One iteration of the extracted length decoder. Increment the cursor
only after a read, including the overflowing last byte. -/
open Aeneas Aeneas.Std Result names
open OverflowMode
namespace Wasm.Room

abbrev load (bytes : Bytes) (i : Std.Usize) :=
  core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes i

theorem fetch (bytes : Bytes) (i : Std.Usize) (b : Std.U8) (xs : List Std.U8)
    (atByte : bytes.val.drop i.val = b::xs) :
    load bytes i = ok (some b) ∧
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧ bytes.val.drop j.val = xs := by
  have present : bytes.val[i.val]? = some b := by rw [← List.head?_drop,atByte]; rfl
  have cap := Slice.length_ineq bytes
  have lt : i.val < bytes.val.length := List.getElem?_eq_some_iff.mp present |>.choose
  have le : i.val + (1#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    scalar_tac
  obtain ⟨j,hj,eq⟩ := returned (UScalar.add_spec (x := i) (y := 1#usize) le)
  simp at eq
  refine ⟨?_,j,hj,eq,?_⟩
  · change ok bytes.val[i.val]? = _
    rw [present]
  · rw [eq,← List.drop_drop,atByte]
    rfl

theorem overflow (bytes : Bytes) (i j : Std.Usize) (v : Std.U64) (b : Std.U8)
    (readByte : load bytes i = ok (some b)) (next : i + 1#usize = ok j)
    (excess : 1 < b.val) :
    uleb_loop.body bytes i v 63#i32 = ok (.done (none,j)) := by
  unfold load at readByte
  have bad : b > 1#u8 := excess
  simp only [uleb_loop.body,readByte,core.option.Try.branch,bind_ok,liftAddSize next,ite_true,ite_eq_left bad]

theorem lastByte (bytes : Bytes) (i j : Std.Usize) (v : Std.U64) (b : Std.U8) (k : Std.I32)
    (readByte : load bytes i = ok (some b)) (next : i + 1#usize = ok j)
    (lo : 0 ≤ k.val) (hi : k.val ≤ 56 ∨ (k.val = 63 ∧ b.val ≤ 1))
    (room : v.val < 2^k.toNat) (stop : b.val < 128) :
    ∃ w : Std.U64, uleb_loop.body bytes i v k = ok (.done (some w,j)) ∧
      w.val = v.val + b.val * 2^k.toNat := by
  obtain ⟨z,hz,sum,_⟩ := accumulate v b k lo hi room
  refine ⟨v ||| z,?_, by simpa only [Nat.mod_eq_of_lt stop] using sum⟩
  unfold load at readByte
  have done := (high b).mpr stop
  simp only [uleb_loop.body,readByte,core.option.Try.branch,bind_ok,liftAddSize next]
  split
  · rename_i eq
    have small : ¬ b > 1#u8 := by
      change ¬ 1 < b.val
      rw [eq] at hi
      simp at hi
      omega
    simp only [ite_eq_right small,lift,bind_ok,left64 hz,done,ite_true]
  · simp only [lift,bind_ok,left64 hz,done,ite_true]

theorem moreBytes (bytes : Bytes) (i j : Std.Usize) (v : Std.U64) (b : Std.U8) (k : Std.I32)
    (readByte : load bytes i = ok (some b)) (next : i + 1#usize = ok j)
    (lo : 0 ≤ k.val) (hi : k.val ≤ 56) (room : v.val < 2^k.toNat) (go : ¬ b.val < 128) :
    ∃ (w : Std.U64) (q : Std.I32), uleb_loop.body bytes i v k = ok (.cont (j,w,q)) ∧
      w.val = v.val + b.val % 128 * 2^k.toNat ∧
      q.val = k.val + 7 ∧ w.val < 2^q.toNat := by
  obtain ⟨z,hz,sum,bound⟩ := accumulate v b k lo (.inl hi) room
  obtain ⟨q,hq,eq⟩ := returned
    (IScalar.add_spec (x := k) (y := 7#i32) (by scalar_tac) (by scalar_tac))
  change q.val = k.val + 7 at eq
  refine ⟨v ||| z,q,?_,sum,eq,?_⟩
  · unfold load at readByte
    have early : k ≠ 63#i32 := by intro e; rw [e] at hi; contradiction
    have again := mt (high b).mp go
    simp only [uleb_loop.body,readByte,core.option.Try.branch,bind_ok,addSize next,ite_eq_right early,
      lift,left64 hz,ite_eq_right again,addShift hq]
  · rw [show Std.I32.toNat q = Std.I32.toNat k + 7 by simp; omega]
    exact bound

end Wasm.Room
