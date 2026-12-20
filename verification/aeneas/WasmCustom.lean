import WasmLength
import WasmNameRange

/-! X84. Both the length field and the name are restricted to one section.
The wire specification compares the full natural-number length against
the remaining capacity, even when it does not fit in a machine word. -/
open Aeneas Aeneas.Std Result names
namespace Wasm.Room

def payloadName (xs : List Std.U8) (base : Nat) : Option (List Std.U8 × Nat) :=
  let (used,size) := digits 10 xs
  size.bind (readName xs base used)

def custom (image : List Std.U8) (base stop : Nat) : Option (List Std.U8 × Nat) :=
  if base ≤ stop ∧ stop ≤ image.length then
    payloadName (image.slice base stop) base
  else none

private theorem inRange (s : Bytes) (base : Nat) :
    (fit (digits 10 s.val).2).bind (readName s.val base (digits 10 s.val).1) =
      payloadName s.val base := by
  unfold payloadName fit
  have limit : Std.Usize.max ≤ Std.U64.max := by
    rcases Std.Usize.bounds_eq with h | h
    · rw [h]
      scalar_tac
    · exact h.le
  have cap : s.val.length < 2^64 := by
    have h := (Slice.length_ineq s).trans limit
    scalar_tac
  cases hd : digits 10 s.val with
  | mk k len =>
    cases len with
    | none => rfl
    | some n =>
      by_cases ok : n < 2^64
      · simp only [Option.filter_some,decide_eq_true ok,ite_true]
      · have large : ¬ k + n ≤ s.val.length := by omega
        simp only [Option.filter_some,decide_eq_false ok,Bool.false_eq_true,ite_false,
          Option.bind_none,Option.bind_some,readName,ite_eq_right large]

theorem isolated (image : Bytes) (sec : Section) :
    custom_name image sec ⦃ answer =>
      view answer = custom image.val sec.payload.val sec.end.val ⦄ := by
  unfold custom_name custom
  rcases bounds image sec.payload sec.end with ⟨miss,invalid⟩ | ⟨s,read,lo,hi,part⟩
  · unfold window at miss
    simp [miss,invalid,core.option.Try.branch,core.option.FromResidual.from_residual,view]
  have cap : sec.payload.val + s.val.length ≤ Std.Usize.max := by
    have limit := Slice.length_ineq image
    rw [part,List.slice_length]
    omega
  unfold window at read
  rw [ite_eq_left (And.intro lo hi),← part,← inRange s sec.payload.val]
  simp only [read,core.option.Try.branch,bind_ok]
  apply WP.spec_bind (lengthField s 0#usize)
  rintro ⟨len,used⟩ ⟨val,moved⟩
  simp at val moved
  rw [← val,← moved]
  cases len with
  | none => simp [view,core.option.FromResidual.from_residual]
  | some n => simpa only [uncurry,bind_ok,Option.map_some,Option.bind_some] using exactName s sec.payload used n cap

theorem nameBytes (image : List Std.U8) (base stop : Nat)
    (start : base ≤ stop) (limit : stop ≤ image.length) :
    custom image base stop =
      let (used,size) := digits 10 (image.slice base stop)
      size.bind fun n =>
        if base + used + n ≤ stop then
          some (image.slice (base + used) (base + used + n),base + used + n)
        else none := by
  rw [custom,ite_eq_left (And.intro start limit),payloadName]
  rcases h : digits 10 (image.slice base stop) with ⟨used,_|n⟩
  · rfl
  change readName (image.slice base stop) base used n =
    if base + used + n ≤ stop then
      some (image.slice (base + used) (base + used + n),base + used + n) else none
  rw [readName,List.slice_length]
  by_cases fit : base + used + n ≤ stop
  · rw [ite_eq_left (by omega),ite_eq_left fit,← Nat.add_assoc]
    have take : min n (stop - base - used) = n := by omega
    simp only [List.slice,List.drop_take,List.take_take,List.drop_drop,
      Nat.add_sub_cancel_left,take]
  · rw [ite_eq_right (by omega),ite_eq_right fit]

#print axioms isolated
#print axioms nameBytes
end Wasm.Room
