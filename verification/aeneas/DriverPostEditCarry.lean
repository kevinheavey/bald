import DriverPostEditTrace

/-! Provenance at the rebind. Check the entire write set of each live
root, including field writes. Only direct moves from untouched inputs
are accepted. The separate block equalities check the non-write events
and the arguments of the one call on these paths. -/
namespace DriverPostEdit
open Aeneas.Control Data Control_bald_elf_finish
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- files, file indices, DSOs and their indices, needed, args, discarded,
the whole resolution (including ranks), pre_core, and icf_folds. -/
def roots := ["_24", "_26", "_27", "_28", "_30", "_153",
  localName 601, localName 602, localName 603, localName 915]

def writesAt (ws : List Write) (p : String) :=
  ws.filter fun w => w.place == p || (p ++ ".").toList.isPrefixOf w.place.toList

def origin (ws : List Write) (p : String) : Option String :=
  match writesAt ws p with
  | [] => some p
  | [⟨q, .use (.move src .other)⟩] =>
      if p == q && (writesAt ws src).isEmpty then some src else none
  | _ => none

def origins (path : List Nat) : Option (List String) := do
  let rows ← path.mapM data_fn_postEdit.row?
  (roots ++ [localName 978]).mapM (origin rows.flatten)

theorem origins_exact (rel force noDefine : Bool) :
    origins (route rel force noDefine) = some (roots ++ [localName 503]) := by
  cases rel <;> cases force <;> cases noDefine <;> rfl

/-- Any observation of the old inputs, with arbitrary contents and
without comparing or identifying their payloads. The moved options
are observed only through the new binding. -/
def handoff {α : Type} (before : String → α) (path : List Nat) :=
  (origins path).map (List.map before)

theorem carried {α : Type} (before : String → α) (rel force noDefine : Bool) :
    handoff before (route rel force noDefine) =
      some (roots.map before ++ [before (localName 503)]) := by
  simp [handoff, origins_exact]

#print axioms origins_exact
#print axioms carried
end DriverPostEdit
