import DynSearchVerify

open Relr Relr.Dynamic Relr.Dynamic.Search

private def num (x : String) : IO Nat :=
  match x.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"expected integer {x}")

private def file (line : String) : IO Entry := do
  let dev :: ino :: bias :: path :: aliases := line.splitOn " "
    | throw (IO.userError "invalid file line")
  let src : Source := { bytes := ← IO.FS.readBinFile path, bias := ← num bias }
  return ⟨(← num dev,← num ino),(path::aliases).map ascii,src⟩

private def replay (manifest : String) : IO Unit := do
  let result :: root :: env :: order :: rest := (← IO.FS.lines manifest).toList
    | throw (IO.userError "invalid manifest")
  let words := rest.takeWhile (·.startsWith "word ")
  let s : Space := {
    files := ← (rest.drop words.length).mapM file, cwd := [47],
    environment := if env == "-" then [] else (env.splitOn ":").map ascii}
  match certify s (ascii root) with
  | .error e =>
    unless result == "reject" && e == "missing needed path" do
      throw (IO.userError s!"{manifest}: {e}")
  | .ok c =>
    unless result == "accept" do throw (IO.userError s!"accepted {manifest}")
    let paths := c.plan.run.last.loaded.map Opened.path
    unless paths == (order.splitOn " ").map ascii do
      throw (IO.userError s!"{manifest}: mismatched loader paths")
    let scope := scopeOf c.p.objects
    let actual := c.p.objects.flatMap fun o =>
      let mem := relocate scope o.mem o.rs o.src.bias (o.rs.map Request.lower)
      o.rs.map fun r => s!"word {o.src.bias} {r.site} {Elf.peek 8 mem r.site}"
    unless actual.mergeSort (· ≤ ·) == words.mergeSort (· ≤ ·) do
      throw (IO.userError s!"{manifest}: wrong relocation values: {actual} vs {words}")

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected a search manifest")
  for path in args do replay path
