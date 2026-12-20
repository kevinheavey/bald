import DynLifecycle

open Relr.Dynamic Relr.Dynamic.Lifecycle

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "invalid number")
  return n

private def replay (path : String) : IO Unit := do
  let mode::expected::lines := (← IO.FS.lines path).toList
    | throw (IO.userError "invalid lifecycle manifest")
  let mut names : List (Nat × Char) := []
  let mut files := []
  for line in lines do
    let file::base::pairs := line.splitOn " " | throw (IO.userError "missing file")
    let bytes ← IO.FS.readBinFile file
    let src : Source := {
      bytes, bias := ← number base,
      pathName := some (file.toUTF8.data.toList.map UInt8.toNat)}
    files := src :: files
    for pair in pairs do
      let [a,v] := pair.splitOn ":" | throw (IO.userError "bad symbol")
      names := (← number a, Char.ofNat (← number v)) :: names
  let main::libs := files.reverse | throw (IO.userError "missing main")
  let p ← IO.ofExcept (verify main libs)
  match schedule p (mode == "startup") with
  | .error why =>
    unless why == expected do throw (IO.userError s!"{mode}: {why}")
  | .ok s =>
    let render := fun xs : List Nat =>
      String.ofList (xs.map (fun a => (names.lookup a).getD '?'))
    if mode == "startup" then
      unless render (s.start ++ s.stop) == expected do
        throw (IO.userError "startup differs from glibc")
    else if mode == "reopen" then
      let ops := [Change.acquire,.acquire,.release,.release,.acquire,.release]
      let mut count := 0
      let mut trace := ""
      for op in ops do
        let some (after,calls) := Lifecycle.run s [op] count | throw (IO.userError "unexpected close")
        trace := trace ++ render calls ++ "|"
        count := after
      unless trace == expected do throw (IO.userError s!"glibc emitted {expected}, expected {trace}")
      let some (0,calls) := Lifecycle.run s ops 0 | throw (IO.userError "unbalanced handles")
      unless render calls == expected.replace "|" "" && (Lifecycle.run s (ops ++ [.release]) 0).isNone do
        throw (IO.userError "wrong accumulated callbacks")
    else throw (IO.userError s!"accepted {mode}")

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "missing lifecycle cases")
  for path in args do replay path
