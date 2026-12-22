import ElfReplaceBudget

/-! One amount against two limits. -/
open Aeneas Aeneas.Std Result bald_elf_replace_budget
namespace LazyBudgetCases

/-- A driver scan with a chosen outcome, which may be a failure. -/
def scan : core.ops.function.FnOnce (Result Bool) Unit Bool := { call_once := fun r _ => r }

def found (amount native rust : Std.U64) (outcome : Result Bool) : Option (Option Nat) :=
  match (exceeded core.cmp.OrdU64 core.marker.CopyU64 scan amount native rust outcome).match with
  | .ok limit => some (limit.map (·.val))
  | _ => none

def BudgetSmaller := found 5#u64 8#u64 4#u64 (ok true)
def BudgetScan := found 5#u64 4#u64 4#u64 (fail .panic)

end LazyBudgetCases
