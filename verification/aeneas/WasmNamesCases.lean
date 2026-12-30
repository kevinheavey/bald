import WasmGcRoots

/-! Which definitions are queued for the names of an option. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_roots
namespace WasmNamesCases

abbrev Ref := Std.Usize × Std.Usize

/-- The linker makes the name with one letter. Of the others, those with an even number have a definition. Nothing is an error. -/
def naming : names.Naming Unit where
  settled _ n := ok (decide (n.val.length = 1), ())
  definition _ n := ok (match n.val.length with
    | 0 => some ((0#usize, 0#usize), "")
    | 1 => some ((0#usize, 1#usize), "")
    | 2 => some ((0#usize, 2#usize), "")
    | _ => none)
  «export» _ _ _ := ok (.Ok (), ())
  missing _ _ := ok (.Ok (), ())

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def queued : Option (List Nat) :=
  match (names.export_names naming () (slice ["", "a", "ab", "abc"]) (.new _)).match with
  | .ok (.Ok _, _, q) => some (q.val.map (·.2.val))
  | _ => none

/-- The definition of each name is queued. -/
def NamesQueued := queued
/-- But not of a name that the linker makes. -/
def NamesSettled := queued

def answer (m : Result Bool) : Option Bool := match m.match with | .ok b => some b | _ => none

/-- C code can't name a section with a dot. -/
def MadeName := answer (made.identifier (toStr "a.b"))
/-- A program that a loader places has an end of its data. -/
def MadeKind := answer (made.defines .DataEnd true false)

end WasmNamesCases
