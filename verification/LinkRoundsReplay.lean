import LinkRoundEvidence

open LinkAdoption LinkObjects LinkRounds

def main (args : List String) : IO Unit := do
  let dir :: size :: files := args | throw (IO.userError "expected snapshot and object names")
  let paths := files.takeWhile (· != ":")
  let rest := (files.drop paths.length).drop 1
  let edits := rest.takeWhile (· != ":")
  let moved := names ((rest.drop edits.length).drop 1)
  unless !edits.isEmpty && decide paths.Nodup do throw (IO.userError "invalid movement inputs")
  let data ← paths.mapM fun p => IO.FS.readBinFile (System.FilePath.mk dir / System.FilePath.mk p)
  let (source,_) ← IO.ofExcept (decode data [] none)
  let f : Files := ⟨paths,data,source.regular,← IO.ofExcept (edits.mapM (index paths)),
    ← IO.ofExcept (number size)⟩
  let input ← IO.getStdin
  let mut last := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mut rows := [line.trimAscii.toString.splitOn " "]
    for _ in [:10] do
      rows := (← input.getLine).trimAscii.toString.splitOn " " :: rows
    rows := rows.reverse
    let current ← IO.ofExcept (step f last rows)
    -- A removed reader must fail the independent ELF comparison.
    if rows[6]!.length > 1 then
      match step f last (rows.set 6 ["users"]) with
      | .error "inconsistent movement users or missing whole input" => pure ()
      | _ => throw (IO.userError "failed to detect omitted movement reader")
    -- Exercise the inventory, user, request, charge and state comparisons.
    for (i,change) in [(1,["before"]),(4,["addresses"]),(5,["accumulated"]),
        (6,rows[6]! ++ ["unknown.o:0"]),(7,["objects","0","0"]),
        (8,["bytes","0","0"]),(9,["after"]),(10,["done","0"])] do
      if let .ok _ := step f last (rows.set i change) then
        throw (IO.userError s!"accepted changed movement row {i}")
    last := some current
  let some result := last | throw (IO.userError "missing movement sequence")
  unless moved.all result.names.contains do throw (IO.userError "movement request missing for changed address")
  IO.println result.rounds
