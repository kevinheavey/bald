import LimitGrowth
import LimitFormat

/-! One specification for a layout request and both production
reporters. The order of the fields also determines the order of
messages when later checks run on values that already failed. -/
open Aeneas Aeneas.Std Result limits
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Limits

abbrev policy (x : LimitErrors) := bounds x.config.page x.memory64
abbrev want (x : LimitErrors) := needed x.heap_base x.config.heap
abbrev pages (x : LimitErrors) := start (policy x) (want x) x.config.initial
abbrev grow (x : LimitErrors) := growth (policy x) (pages x) x.shared x.pic x.config.maximum
abbrev descriptor (x : LimitErrors) : MemoryType :=
  ⟨pages x,grow x,x.config.page,x.memory64⟩

abbrev firstField (x : LimitErrors) := heapErrors (policy x) x.heap_base x.config.heap
abbrev secondField (x : LimitErrors) := initialErrors (policy x) (want x) x.config.initial
abbrev thirdField (x : LimitErrors) := maximumErrors (policy x) (pages x) x.config.maximum
def fields (x : LimitErrors) := firstField x ++ secondField x ++ thirdField x

abbrev encoding (x : LimitErrors) := format (policy x) (pages x) x.config.maximum (grow x)
def formatted (x : LimitErrors) : Checked MemoryType :=
  match encoding x with
  | .Ok () => .Ok (descriptor x)
  | .Err e => .Err e

theorem prefixCount (x : LimitErrors) : (firstField x ++ secondField x).length ≤ 5 := by
  rw [List.length_append]
  exact Nat.add_le_add (heapCount _ _ _) (initialCount _ _ _)

theorem count (x : LimitErrors) : (fields x).length ≤ 8 := by
  rw [fields,List.length_append]
  exact Nat.add_le_add (prefixCount x) (maximumCount _ _ _)

theorem saved {α} (xs es : Errors) (v : Checked α) :
    finish collect xs es v = (v,collect.state (xs ++ es)) := rfl

theorem all (x : LimitErrors) :
    MemoryConfig.check_limits collect.impl x.config x.heap_base x.memory64 x.shared x.pic
      (collect.state []) = ok (formatted x,collect.state (fields x)) := by
  have hp := positive x.config.page x.memory64
  have read := initial collect (policy x) hp (want x) x.config.initial (firstField x)
    (heapCount _ _ _)
  have last := growthCheck collect (policy x) hp (pages x) x.config.maximum x.shared x.pic
    (firstField x ++ secondField x) (prefixCount x)
  have final := formatCheck (policy x) hp (pages x) x.config.maximum (grow x)
  cases h : encoding x <;>
    simp only [MemoryConfig.check_limits,new,heap collect,saved,List.nil_append,
      read,last,final,bind_ok,uncurry,CoreOpsTry.branch,propagate,formatted,h,fields,descriptor]

#print axioms count
#print axioms all
end Wasm.Limits
