import PeLinkFlat
import PeLinkReadArchive

/-! `/out:FILE /entry:NAME /base:NUMBER /opt:noref /wholearchive:FILE INPUT...`

Writes the memory contents from address BASE+4096 up. Prints the entry
point's address, then the address, name and file of each global symbol. -/
open CoreLink PeLink

private structure Options where
  out : String := "out.bin"
  base : Nat := 0x140000000
  roots : List String := []
  collect : Bool := true
  inputs : List (String × Bool) := []

private def parse (o : Options) (arg : String) : Result Options := do
  if !arg.startsWith "/" then return {o with inputs := (arg,false) :: o.inputs}
  let name::rest := arg.splitOn ":" | throw s!"unknown option {arg}"
  let value := ":".intercalate rest
  match name.toLower, value with
  | "/out", v => return {o with out := v}
  | "/entry", v | "/include", v => return {o with roots := o.roots ++ [named v]}
  | "/base", v => match v.toNat? with
    | some n => return {o with base := n}
    | none => throw s!"invalid number {v}"
  | "/opt", "noref" => return {o with collect := false}
  | "/opt", "ref" => return {o with collect := true}
  | "/wholearchive", v => return {o with inputs := (v,true) :: o.inputs}
  | _, _ => throw s!"unknown option {arg}"

private def run (args : List String) : IO Unit := do
  let o ← get ((← Command.expand .windows 16 args).foldlM parse {})
  let inputs ← o.inputs.reverse.mapM fun (path,whole) => do readInput path (← Disk.read path) whole
  let x ← get (Flat.link o.base o.collect inputs o.roots)
  IO.FS.writeBinFile o.out (← get x.emit).val
  let address := fun (name : String) => do
    let d ← x.resolved.named name
    let t ← (x.address d).toOption
    return (x.base+t.rva,x.resolved.table.files[d.1]!)
  let entry := o.roots.head?.bind fun name => (address name).map (·.1)
  IO.println s!"{entry.getD 0}"
  for g in x.resolved.table.globals do
    if let some (a,path) := address g.name then IO.println s!"{a}\t{g.name}\t{path}"

def main (args : List String) : IO UInt32 := do
  try run args; return 0
  catch e => IO.eprintln s!"pe-flat: {e}"; return 1
