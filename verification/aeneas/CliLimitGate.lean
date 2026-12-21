import CliLimitSetting
import CliGuardPath

/-! The parser tests the second byte before calling the COFF handler.
Prove that this fast path cannot skip a relevant spelling. -/
open Aeneas Aeneas.Std Result CliText CliSlot CliNumeric
namespace CliLimit

def candidate (xs : Key) : Bool :=
  xs[1]? == some 101#u8 || xs[1]? == some 69#u8 || xs[1]? == some 63#u8

theorem relevant (xs : Key) (hit : matchesKey xs) : candidate xs = true := by
  by_cases q : xs[1]? = some 63#u8
  · simp [candidate,q]
  have first : (foldCase ((body xs).take 11))[0]? = some 101 :=
    hit.2 ▸ (by decide +kernel)
  have h : xs.tail.head? ≠ some 63#u8 := by simpa using q
  simp only [foldCase, List.getElem?_map, List.getElem?_take, show 0 < 11 by decide, ↓reduceIte,
    body,keyOffset,h,show (1#usize).val = 1 by rfl, List.getElem?_drop, Nat.add_zero,
    Option.map_eq_some_iff] at first
  obtain ⟨b,head,val⟩ := first
  have one : b = 101#u8 ∨ b = 69#u8 := by
    rw [UScalar.eq_equiv, UScalar.eq_equiv]
    change b.val = 101 ∨ b.val = 69
    split at val <;> omega
  rcases one with rfl|rfl <;> simp [candidate,head]

def supported : CliWidths.Driver → Bool
  | .Native | .Coff => true
  | _ => false

def selected (d : CliWidths.Driver) (w : Str) (old : Bool) :=
  if supported d then plan w (decide (d = .Coff)) old else none

def handle (d : CliWidths.Driver) (w : Str) (old : Bool) : Result (Option State) := do
  if candidate (bytes w) && supported d then
    let raw ← setting w (decide (d = .Coff)) old
    ok (raw.map observe)
  else ok none

theorem gate (d : CliWidths.Driver) (w : Str) (old : Bool) (valid : AsciiEdges w) :
    handle d w old = ok (selected d w old) := by
  obtain ⟨v,h,eq⟩ := update w (decide (d = .Coff)) old valid
  unfold handle selected
  cases hs : supported d <;> simp [h,eq]
  by_cases key : matchesKey (bytes w)
  · simp [relevant _ key]
  · simp [plan,key]

end CliLimit
