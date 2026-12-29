import WasmLinkValidFields
import WasmLinkRead

/-! Say which functions of object files and archives have an index without its relocation, or a relocation elsewhere:

    WasmLinkRelatedMain a.o libc.a -/
open WasmLink WasmLink.Meaning CoreLink

def unrelated (o : ObjectFile) : List Nat :=
  (List.range o.module.functions.size).filter fun i => !related o o.module.functions[i]!.body (o.code[i]?.getD #[]).toList

def main (args : List String) : IO UInt32 := do
  let mut files := 0
  let mut functions := 0
  let mut bad := 0
  for path in args do
    let input ← readFile (m := IO) path
    let objects := match input with
      | .object o => #[o]
      | .archive _ os _ => os
      | .shared .. => #[]
    for o in objects do
      files := files+1
      functions := functions+o.module.functions.size
      for i in unrelated o do
        bad := bad+1
        IO.eprintln s!"{o.path}: function {i}"
  IO.println s!"{files} files, {functions} functions, {bad} not related"
  return if bad = 0 then 0 else 1
