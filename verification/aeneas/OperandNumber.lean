import OperandDecimal

/-! A missing operand selects its default. A malformed one writes a
sticky error in just that slot and contributes zero to further checks. -/
open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

def numeric (fallback : Std.U64) : Option Str → Std.U64
  | none => fallback
  | some s => (count s).getD 0#u64

def bad : Option Str → Bool
  | none => false
  | some s => (count s).isNone

theorem number (w : Words) (fixed : Bool) (k : Operand) (d : Std.U64) (old : Fields Bool) :
    Requests.number (requests w fixed) k d old.row =
      ok (numeric d (w.read k), (if bad (w.read k) then old.put k true else old).row) := by
  simp only [Requests.number, lift, bind_ok, stored, ← Fields.index.eq_def]
  cases h : w.read k with
  | none => rfl
  | some s =>
    simp only [plus, bind_ok, decide_eq_true_eq, numeric, bad, count, parsed]
    by_cases hplus : (codes s).head? = some 43
    · simp [hplus, Fields.update]
    · simp only [hplus, ↓reduceIte, core.str.Str.parse,
        core.num.FromStrI64.from_str, bind_ok]
      cases core.num.decimal.signed .I64 s <;> simp [Fields.update]

def flags (w : Words) : Fields Bool :=
  ⟨bad w.heap, bad w.initial, bad w.maximum, bad w.page⟩

theorem untouched :
    Array.repeat 4#usize false = (⟨false, false, false, false⟩ : Fields Bool).row := by
  apply Aeneas.Std.Array.ext
  simp [Array.repeat, Fields.row]

theorem record (w : Words) (fixed : Bool) (k : Operand) (d : Std.U64) (old : Fields Bool)
    (free : old.read k = false) :
    Requests.number (requests w fixed) k d old.row =
      ok (numeric d (w.read k), (old.put k (bad (w.read k))).row) := by
  rw [number]
  cases bad (w.read k)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases k <;> simp [Fields.read] at free <;> simp [Fields.put, ← free]
  · rfl

#print axioms number
#print axioms untouched
#print axioms record

end Wasm.Operands
