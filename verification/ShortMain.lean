import ShortCheck

/-! `ShortMain ENTRY PROGRAM[,PROGRAM]... OBJECT... +MEMBER...` says for each program whether it is a correct link of these
files. A plus marks a file that comes from an archive.

`ShortMain --map PROGRAM FILE` writes what the model of the kernel puts into memory to a file, and prints the address, size and
access of each segment. A test compares this with a process. -/
open Short Short.Check

def verify (g : Bound) (entry : List Nat) (path : String) : IO Bool := do
  let b ← IO.FS.readBinFile path
  let r : Except String Layout := do
    let l ← (solve g b entry).mapError ("search: " ++ ·)
    check g b l entry
    return l
  match r with
  | .ok l =>
    let n := (l.kept.map fun q => g.x[q.1]!.relocs[q.2]!.length).sum
    IO.println s!"correct {path}: {l.kept.length} sections, {n} references, {l.choices.length} resolvers"
    return true
  | .error e => IO.println s!"wrong {path}: {e}"; return false

def map (path out : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let r := ready b []
  let mut bytes := .empty
  for h in r.loads do
    let first := h.address/page*page
    let size := up page (h.address+h.size)-first
    IO.println s!"{first} {size} {r.access first}"
    for i in [:size] do
      match r.memory (first+i) with
      | some (.byte c) => bytes := bytes.push c.toUInt8
      | _ => throw (.userError "no memory")
  for c in (lists b) do IO.println s!"resolver {c.site} {c.resolver}"
  IO.FS.writeBinFile out bytes

def main : List String → IO UInt32
  | ["--map",path,out] => do map path out; return 0
  | entry :: paths :: files => do
    let x ← files.toArray.mapM fun f => do
      let member := f.startsWith "+"
      return readObject (← IO.FS.readBinFile (if member then (f.drop 1).toString else f)) member
    let g := bind x
    let ok ← (paths.splitOn ",").mapM (verify g (ascii entry))
    return if ok.all id then 0 else 1
  | _ => do IO.eprintln "usage: ShortMain ENTRY PROGRAM[,PROGRAM]... OBJECT... [+MEMBER]..."; return 2
