import DriverPostPolicyResolution

/-! Evaluate the actual typed move/tuple fragment. A source must be
available and a tuple has two separate destinations. Preserve order so
a second write to the same place would replace the first lookup. -/
namespace DriverPostPolicy
open Aeneas.Control.Data Control_bald_elf_finish
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Local bindings, as distinct from changes through a mutable borrow
of the file vector. Check all normal rows in the interval, even the
branches off the selected route. -/
def bindings (t : Table) : List (Nat × String) :=
  (List.range 464).flatMap fun pc =>
    ((t.row? pc).getD []).filterMap fun w =>
      if ["_17","_18","_24","_153","_154"].contains w.place then some (pc,w.place) else none

theorem locals : bindings data_fn_finish =
    [(1,"_17"),(1,"_18"),(1,"_24"),(50,"_154"),(50,"_153")] := by decide +kernel

abbrev Env (α : Type) := List (String × α)

def transfer {α : Type} (env : Env α) (w : Write) : Option (Env α) := do
  match w.value with
  | .use (.move p .other) => return (w.place, ← env.lookup p) :: env
  | .construct _ none [.move p .other,.move q .other] =>
    return (w.place ++ ".0", ← env.lookup p) :: (w.place ++ ".1", ← env.lookup q) :: env
  | _ => none

def written {α : Type} (trace : Trace) (definitions versions : α) : Option (α × α) := do
  let (writes, some 460) ← trace | none
  let env ← writes.foldlM transfer [("_17",definitions),("_18",versions)]
  return (← env.lookup (slot 602 ++ ".lazy_definitions"), ← env.lookup (slot 602 ++ ".lazy_default_versions"))

theorem installed {α : Type} (definitions versions : α) :
    written (caller 9 451 []) definitions versions = some (definitions,versions) := by
  rw [stores]
  rfl

/-- A wrong component still produces a well-formed pair, but the first
table then contains versions. Missing either store produces no pair. -/
theorem reject :
    written (some (assignments.take 8, some 460)) 7 9 = none ∧
    written (some (assignments.set 3 (move (slot 837) (slot 839 ++ ".1")), some 460)) 7 9 = some (9,9) ∧
    written (some (assignments.set 6 (move (slot 602 ++ ".globals") (slot 842)), some 460)) 7 9 = none :=
  ⟨rfl,rfl,rfl⟩

#print axioms locals
#print axioms installed
#print axioms reject
end DriverPostPolicy
