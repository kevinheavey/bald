import LimitPlan

/-! The three field tests as inequalities on natural numbers. The
command line tests use wrapping for a rejected layout's cursors. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

abbrev base (x : LimitErrors) := x.heap_base.val
abbrev size (x : LimitErrors) := x.config.heap.val
abbrev required (x : LimitErrors) := base x + size x
abbrev unit (x : LimitErrors) := (policy x).page.val
abbrev cli (x : LimitErrors) := (policy x).cli_bytes.val
abbrev limit (x : LimitErrors) := (policy x).encodable.val

theorem needVal (x : LimitErrors) : (want x).val = required x % 2^64 :=
  by simp [want,needed,required,base,size,Std.U64.size,Std.U64.numBits]

theorem available (f v : Std.U64) :
    (core.num.U64.saturating_sub f v).val = f.val - v.val := by
  change (BitVec.ofNat 64 (max 0 (f.val - v.val))).toNat = _
  have := lt f
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.max_eq_right (by omega)]

theorem absent (p : Prop) [Decidable p] (e : LimitError) : note p e = [] ↔ ¬p := by
  by_cases h : p <;> simp [note,h]

def HeapOK (x : LimitErrors) : Prop :=
  size x % unit x = 0 ∧ (size x = 0 ∨ required x ≤ cli x)

def InitialOK (x : LimitErrors) : Prop :=
  ∀ n, x.config.initial = some n →
    (bytes n).val % unit x = 0 ∧ (want x).val ≤ (bytes n).val ∧ (bytes n).val ≤ cli x

def MaximumOK (x : LimitErrors) : Prop :=
  ∀ n, x.config.maximum = .Bytes n →
    (bytes n).val % unit x = 0 ∧ (pages x).val * unit x % 2^64 ≤ (bytes n).val ∧
    (bytes n).val ≤ cli x

theorem checkHeap (x : LimitErrors) : firstField x = [] ↔ HeapOK x := by
  simp only [firstField,heapErrors,List.append_eq_nil_iff,absent,not_not,not_lt,available,
    HeapOK,size,unit,required,base,cli]
  omega

theorem checkInitial (x : LimitErrors) : secondField x = [] ↔ InitialOK x := by
  cases h : x.config.initial <;> simp [secondField,initialErrors,InitialOK,h,absent,unit,cli]

theorem checkMaximum (x : LimitErrors) : thirdField x = [] ↔ MaximumOK x := by
  cases h : x.config.maximum <;>
    simp [thirdField,maximumErrors,MaximumOK,h,absent,unit,cli,floorBytes,Std.U64.size,Std.U64.numBits]

theorem clean (x : LimitErrors) :
    fields x = [] ↔ HeapOK x ∧ InitialOK x ∧ MaximumOK x := by
  simp only [fields,List.append_eq_nil_iff,checkHeap,checkInitial,checkMaximum,and_assoc]

#print axioms checkHeap
#print axioms clean
end Wasm.Limits
