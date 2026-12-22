import PeLinkImageCheck

/-! Check finished PE files. Each argument gets one line of JSON, with
either the reason it was refused or what was found, so that a test can
compare it with other tools. -/
namespace PeLink

private def quoted (s : String) : String :=
  let digits := fun n => String.ofList (Nat.toDigits 16 n)
  "\"" ++ String.join (s.toList.map fun c =>
    if c.toNat < 32 ∨ c.toNat > 126 ∨ c = '"' ∨ c = '\\' then
      "\\u" ++ String.ofList (List.replicate (4-(digits c.toNat).length) '0') ++ digits c.toNat
    else c.toString) ++ "\""

private def list (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

private def object (xs : List (String × String)) : String :=
  "{" ++ ",".intercalate (xs.map fun x => quoted x.1 ++ ":" ++ x.2) ++ "}"

private def pair (p : Nat × Nat) : String := list [toString p.1,toString p.2]

private def optional? (f : α → String) (x : Option α) : String := (x.map f).getD "null"

private def imported : ImportName → String
  | .ordinal n => list [toString n]
  | .named s hint => list [quoted s,toString hint]

def View.json (v : View) : String := object [
  ("machine",toString v.machine.code), ("library",toString v.library), ("base",toString v.base),
  ("entry",optional? toString v.entry), ("subsystem",toString v.subsystem),
  ("characteristics",toString v.characteristics), ("protections",toString v.protections),
  ("imageSize",toString v.imageSize), ("headerSize",toString v.headerSize),
  ("sectionAlign",toString v.sectionAlign), ("fileAlign",toString v.fileAlign),
  ("stack",pair v.stack), ("heap",pair v.heap),
  ("regions",list (v.regions.toList.map fun r => list ([quoted r.name] ++
    [r.address,r.size,r.offset,r.stored,r.read.toNat,r.write.toNat,r.execute.toNat].map toString))),
  ("directories",list (v.directories.toList.map pair)),
  ("handles",list (v.handles.toList.map toString)),
  ("imports",list (v.imports.toList.map fun x => list [quoted x.library,toString x.delayed,
    list (x.slots.toList.map fun s => list [toString s.1,imported s.2])])),
  ("exportName",optional? quoted v.exportName),
  ("exports",list (v.exports.toList.map fun x => list [toString x.ordinal,list (x.names.map quoted),
    match x.target with | .address r => toString r | .forward s => quoted s])),
  ("relocations",list (v.relocations.toList.map pair))]

end PeLink

def main (paths : List String) : IO Unit := do
  for path in paths do
    match PeLink.inspect (← IO.FS.readBinFile path) with
    | .error e => IO.println s!"\{\"error\":{PeLink.quoted e}}"
    | .ok v => IO.println v.val.json
