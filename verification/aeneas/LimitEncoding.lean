import LimitPublic
import LimitRules

/-! Expose the descriptor checks as three independent inequalities. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

def PageOK (x : LimitErrors) : Prop := (pages x).val ≤ limit x

def MaxPageOK (x : LimitErrors) : Prop :=
  ∀ n, x.config.maximum = .Bytes n → (bytes n).val / unit x ≤ limit x

def GrowthOK (x : LimitErrors) : Prop :=
  ∀ n, cap (grow x) = some n → (pages x).val ≤ n.val

theorem format_ok (x : LimitErrors) :
    encoding x = .Ok () ↔ PageOK x ∧ MaxPageOK x ∧ GrowthOK x := by
  unfold encoding format PageOK MaxPageOK GrowthOK
  cases m : x.config.maximum <;> cases g : cap (grow x) <;>
    simp [explicit,unit,limit] <;> split_ifs <;> simp_all

theorem silent (x : LimitErrors) :
    reports x = [] ↔ fields x = [] ∧ encoding x = .Ok () := by
  cases f : fields x with
  | cons => simp [reports,f]
  | nil => cases e : encoding x <;> simp [reports,f,e]

theorem accepts (x : LimitErrors) :
    outcome x = .Ok (descriptor x) ↔ reports x = [] := by
  cases f : fields x with
  | cons => simp [reports,outcome,verdict,firstOr,f]
  | nil => cases e : encoding x <;> simp [reports,outcome,verdict,firstOr,formatted,f,e]

theorem rejects (x : LimitErrors) :
    outcome x = .Err x ↔ reports x ≠ [] := by
  cases f : fields x with
  | cons => simp [reports,outcome,verdict,firstOr,f]
  | nil => cases e : encoding x <;> simp [reports,outcome,verdict,firstOr,formatted,f,e]

#print axioms format_ok
#print axioms silent
#print axioms accepts
#print axioms rejects
end Wasm.Limits
