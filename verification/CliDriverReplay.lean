import CliDriver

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
    let t := resolve origin (front == "1") (if env.isEmpty then none else some env) ws
    let g := grammar origin t.isPe false
    let groups := (CliGroups.split (arity (origin == .elf)) ws).options
    IO.println (String.intercalate " " ([name g, toString t.isPe, toString (lldSemantics g false),
      toString (elfSyntax g), script (search g), (table g t).map toString |>.getD "-"] ++
      groups.map fun v => toString v.values.length))
