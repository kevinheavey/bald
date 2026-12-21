import LinkReferenceDynamic

/-! Only the command front end accesses files. -/
open LinkReference.Dynamic

private def usage := "usage: link-dynamic (-o|--check) FILE -shared -soname NAME OBJECT"

def main (args : List String) : IO Unit := do
  let [mode,path,"-shared","-soname",name,input] := args | throw (IO.userError usage)
  let j ← IO.ofExcept (prepare (ascii name) (← IO.FS.readBinFile input))
  match mode with
  | "-o" =>
    let b ← IO.ofExcept (link j)
    IO.FS.withFile path .writeNew fun f => f.write b
  | "--check" =>
    let _ ← IO.ofExcept (audit j (← IO.FS.readBinFile path))
    pure ()
  | _ => throw (IO.userError usage)
