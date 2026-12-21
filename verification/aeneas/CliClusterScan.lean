import CliClusterNames
import CliTrieEdge
import CliShortOperand

/-! Walk the letters in order. A valued option terminates the scan
immediately, so the rest of its value cannot be interpreted as flags.
The recorded position excludes the initial dash. -/
open Aeneas Aeneas.Std Result CliText core.iter.traits.iterator
open core.iter.adapters.enumerate
namespace CliCluster
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

abbrev Verdict (T : Type) := core.result.Result (Option T) Invalid

def position : Verdict Std.Usize → Verdict Nat
  | .Ok n => .Ok (n.map UScalar.val)
  | .Err e => .Err e

def lastOnly (b : Std.U8) := b = 105#u8 ∨ b = 114#u8
instance (b : Std.U8) : Decidable (lastOnly b) := by unfold lastOnly; infer_instance

def analyze (start : Nat) (quiet : Bool) : List Std.U8 → Verdict Nat
  | [] => .Ok (some start)
  | b :: bs =>
    if b ∈ switches then
      if lastOnly b ∧ bs ≠ [] then .Err .Unrecognized else
      analyze (start + 1) (quiet || b == 119#u8) bs
    else if b ∈ valued then
      if quiet then .Ok (some start) else .Err .Ambiguous
    else .Ok none

private abbrev It := core.slice.iter.Iter Std.U8

private theorem body (s : Slice Std.U8) (i j : It) (b : Std.U8) (bs : List Std.U8)
    (n m : Std.Usize) (quiet : Bool) (step : core.slice.iter.IteratorSliceIter.next i = ok (some b,j))
    (add : n + 1#usize = ok m) (len : m.val + bs.length = s.val.length) :
    scan_loop.body s ⟨i,n⟩ quiet = ok
      (if b ∈ switches then
         if lastOnly b ∧ bs ≠ [] then .done (.Err .Unrecognized)
         else .cont (⟨j,m⟩,quiet || b == 119#u8)
       else if b ∈ valued then
         if quiet then .done (.Ok (some n)) else .done (.Err .Ambiguous)
       else .done (.Ok none)) := by
  have more : m < s.len ↔ bs ≠ [] := by
    rw [UScalar.lt_equiv]
    change m.val < s.val.length ↔ bs ≠ []
    rw [← List.length_pos_iff]
    omega
  have sameSet : (Array.to_slice (Array.make 21#usize [
        97#u8, 65#u8, 98#u8, 99#u8, 101#u8, 102#u8, 70#u8, 71#u8, 104#u8,
        73#u8, 108#u8, 76#u8, 109#u8, 79#u8, 111#u8, 82#u8, 84#u8, 117#u8,
        89#u8, 121#u8, 122#u8])).val = valued := by decide +kernel
  have eq : (b == 119#u8) = decide (b = 119#u8) := by
    apply Bool.eq_iff_iff.mpr; simp
  have advance : IteratorEnumerate.next (IteratorSliceIter Std.U8) ⟨i,n⟩ = ok (some (n,b),⟨j,m⟩) := by
    simp [IteratorEnumerate.next, step, add]
  rw [scan_loop.body, advance, bind_ok]
  simp only [uncurry, bind_ok, add, spelling,
    nameOfByte, Aeneas.Std.lift, CliNormalize.contains, sameSet, eq,
    decide_eq_true_eq]
  by_cases flag : b ∈ switches
  · simp only [flag, ↓reduceIte, core.option.Option.is_some, Option.isSome]
    split
    · have last : lastOnly (⟨105#8⟩ : Std.U8) := .inl rfl
      simp only [last, true_and, bind_ok, ↓reduceIte, more]
      split <;> rfl
    · have last : lastOnly (⟨114#8⟩ : Std.U8) := .inr rfl
      simp only [last, true_and, bind_ok, ↓reduceIte, more]
      split <;> rfl
    · rename_i left right
      have normal : ¬ lastOnly b := not_or.mpr ⟨left,right⟩
      simp [normal]
  · simp only [flag, ↓reduceIte, core.option.Option.is_some]
    split_ifs <;> simp_all

theorem walk (s : Slice Std.U8) (quiet : Bool) (n : Std.Usize) {i : It} {bs}
    (trace : IteratorStream.Reads core.slice.iter.IteratorSliceIter.next i bs) (len : n.val + bs.length = s.val.length) :
    ∃ r, scan_loop ⟨i,n⟩ s quiet = ok r ∧ position r = analyze n.val quiet bs := by
  induction trace generalizing n quiet with
  | nil stop =>
    refine ⟨.Ok (some s.len), ?_, ?_⟩
    · unfold scan_loop
      rw [loop.eq_def]
      simp [scan_loop.body, IteratorEnumerate.next, stop]
    · simp [position, analyze]; simpa using len.symm
  | @cons i j b bs step _ ih =>
    obtain ⟨m,add,value⟩ := CliTrie.returned (Usize.add_spec (x := n) (y := 1#usize)
      (by simp at len; scalar_tac))
    change m.val = n.val + 1 at value
    have rest : m.val + bs.length = s.val.length := by simp at len; omega
    unfold scan_loop
    rw [loop.eq_def]
    simp only [body s i j b bs n m quiet step add rest, analyze, bind_ok]
    by_cases switch : b ∈ switches
    · by_cases bad : lastOnly b ∧ bs ≠ []
      · exact ⟨.Err .Unrecognized, by simp [switch,bad], by simp [switch,bad,position]⟩
      · simp only [switch, bad, ↓reduceIte]
        exact (ih (quiet || b == 119#u8) m rest).imp fun _ ⟨call,h⟩ => ⟨call, by rw [← value]; exact h⟩
    · by_cases takes : b ∈ valued
      · cases quiet
        · exact ⟨.Err .Ambiguous, by simp [switch,takes], by simp [switch,takes,position]⟩
        · exact ⟨.Ok (some n), by simp [switch,takes], by simp [switch,takes,position]⟩
      · exact ⟨.Ok none, by simp [switch,takes], by simp [switch,takes,position]⟩

theorem scanned (s : Slice Std.U8) (quiet : Bool) :
    ∃ r, scan s quiet = ok r ∧ position r = analyze 0 quiet s.val := by
  simp only [scan, core.slice.Slice.iter, Iterator.enumerate.trait_default, Iterator.enumerate.default, bind_ok]
  exact walk s quiet 0#usize (IteratorStream.slice s) (by simp)

end CliCluster
