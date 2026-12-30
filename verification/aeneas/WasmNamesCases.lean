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
  optional _ := ok true
  shared _ _ := ok false
  asker _ _ := ok (.Export, ())
  weak _ _ := ok (false, ())
  stub _ _ := ok ()
  no_entry _ _ := ok ()
  no_export _ _ := ok ()

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def queued : Option (List Nat) :=
  match (names.export_names naming () (slice ["", "a", "ab", "abc"]) (.new _)).match with
  | .ok (.Ok _, _, q) => some (q.val.map (·.2.val))
  | _ => none

/-- The definition of each name is queued. -/
def NamesQueued := queued
/-- But not of a name that the linker makes. -/
def NamesSettled := queued

/-- Something asks for a name that nothing defines. The state says whether that is recorded as an error. -/
def absent (asker : names.Asker) (shared weak : Bool) : names.Naming Bool where
  settled w _ := ok (false, w)
  definition _ _ := ok none
  «export» w _ _ := ok (.Ok (), w)
  optional _ := ok false
  shared _ _ := ok shared
  asker w _ := ok (asker, w)
  weak w _ := ok (weak, w)
  stub _ _ := ok true
  no_entry _ _ := ok ()
  no_export _ _ := ok true

/-- Whether such a name is refused. -/
def refused (asker : names.Asker) (shared := false) (weak := false) : Option Bool :=
  match (names.export_names (absent asker shared weak) false (slice ["f"]) (.new _)).match with
  | .ok (.Ok _, w, _) => some w
  | .ok (.Err _, _, _) => some true
  | _ => none

/-- A program needs its entry point, -/
def NamesEntry := refused .Entry
/-- and the exports that options ask for, -/
def NamesExport := refused .Export
/-- and what a library needs, -/
def NamesStub := refused .Library
/-- but another library can have them. -/
def NamesShared := refused .Entry (shared := true)

def answer (m : Result Bool) : Option Bool := match m.match with | .ok b => some b | _ => none

/-- C code can't name a section with a dot. -/
def MadeName := answer (made.identifier (toStr "a.b"))
/-- A program that a loader places has an end of its data. -/
def MadeKind := answer (made.defines .DataEnd true false)

end WasmNamesCases
