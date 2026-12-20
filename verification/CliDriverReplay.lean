import CliChoice

open CliDriver

private def name : Grammar → String
  | .native => "Native"
  | .bfd => "Gnu"
  | .ld => "Ld"
  | .gnuPe => "GnuPe"
  | .elf => "Elf"
  | .mingw => "Mingw"
  | .coff => "Coff"
  | .macho => "Macho"

private def script : Search → String
  | .first => "AtExplicitScript"
  | .before => "BeforeParsing"
  | .parsed => "ParsedDirectories"

/-- The replay fragment includes options whose separate operands change
when switching between GNU and PE or LLVM ELF and MinGW. -/
private def width (g : Grammar) (w : String) (next : Option String) : Nat :=
  match w with
  | "-heap" => if g == .gnuPe || g == .native || g == .mingw then 1 else 0
  | "--heap" | "--stack" => if g == .elf then 0 else 1
  | "--shuffle-sections" => if g == .native || g == .ld || g == .elf then 1 else 0
  | "-shuffle-sections" => if g == .native || g == .ld then 1 else 0
  | "-G" => if g == .elf then 1 else arity (elfSyntax g) w next
  | "--rsp-quoting" | "-rsp-quoting" | "-mllvm" => 1
  | _ => arity (elfSyntax g) w next

private def decode (o : Origin) (backup : Target) (g : Grammar)
    (group : CliGroups.Group) : Option (CliChoice.Offer String) := do
  guard (group.head != "-mllvm" && group.head != "-m486")
  let raw ← selector (elfSyntax g) group
  let selected := (raw.map (target (o == .bfd || o == .ld))).getD backup
  return ⟨selected.isPe, raw⟩

private def resolveArgs (o : Origin) (backup : Target) (ws : List String) : Target :=
  let plan := CliChoice.ofArgs ws width (decode o backup)
  let winner := CliChoice.result o none (CliChoice.history plan o backup.isPe 0)
  (winner.map (target (o == .bfd || o == .ld))).getD backup

private def quoting (group : CliGroups.Group) : Option Bool :=
  match group.head with
  | "--rsp-quoting=windows" | "-rsp-quoting=windows" => some true
  | "--rsp-quoting=posix" | "-rsp-quoting=posix" => some false
  | "--rsp-quoting" | "-rsp-quoting" =>
    match group.values.head? with
    | some "windows" => some true
    | some "posix" => some false
    | _ => none
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let program :: front :: env :: ws := (line.dropEnd 1).toString.splitOn "\t"
      | throw (IO.userError "bad driver input")
    let origin ← match program with
      | "ld.bfd" | "x86_64-linux-gnu-LD.BFD.EXE" => pure Origin.bfd
      | "ld" => pure Origin.ld
      | "ld.lld" => pure Origin.elf
      | "bald" => pure Origin.native
      | _ => throw (IO.userError s!"unmodeled program {program}")
    let supplied := if env.isEmpty then none else some env
    let t := resolveArgs origin (fallback (front == "1") supplied) ws
    let g := grammar origin t.isPe false
    let groups := (CliGroups.split (width g) ws).options
    let mode := if front == "0" && env.isEmpty then
      ((groups.filterMap quoting).getLast?.map toString).getD "-"
    else "skip"
    IO.println (String.intercalate " " ([name g, toString t.isPe, toString (lldSemantics g false),
      toString (elfSyntax g), script (search g), ((table g t).map toString).getD "-", mode] ++
      groups.map fun v => toString v.values.length))
