import DynGroup

/-! Compare the native address of the fixture's one absolute relocation.
Use the same weak mode for the entire verification and byte replay. -/
open Relr.Dynamic

private def replay (line : String) : IO Unit := do
  let [label,mode,observed,p,bp,q,bq,r,br] := line.splitOn "\t"
    | throw (IO.userError "invalid observation")
  let fetch (path base : String) : IO Source := do
    let some n := base.toNat? | throw (IO.userError base)
    return Source.mk (← IO.FS.readBinFile path) n none
  let root ← fetch p bp
  let libs ← [(q,bq),(r,br)].mapM fun (path,base) => fetch path base
  let dw ← match mode with
    | "normal" => pure false
    | "dynamic" => pure true
    | _ => throw (IO.userError s!"{label} invalid weak mode")
  let .ok program := verifyGlibc root libs dw
    | throw (IO.userError s!"{label} rejected by ELF checker")
  let [(owner,req)] := program.objects.flatMap (fun o => o.rs.map (fun r => (o,r)))
    | throw (IO.userError s!"{label} expected one field")
  let .absolute _ 0 := req.expr | throw (IO.userError s!"{label} expected ABS64")
  let addr := Relr.Elf.peek 8 (program.loaded owner) req.site
  unless toString addr == observed do
    throw (IO.userError s!"{label} glibc gave {observed}, Lean gave {addr}")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    replay line.trimAscii.toString
