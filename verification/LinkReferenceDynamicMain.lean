import LinkReferenceDynamic

/-! Only the command front end accesses files. -/
open LinkReference.Dynamic

private def usage := "usage: link-dynamic (-o|--check) FILE -shared -soname NAME [--version NAME] OBJECT [LIBRARY ...]"

def main (args : List String) : IO Unit := do
  let mode::path::"-shared"::"-soname"::name::rest := args | throw (IO.userError usage)
  let (version,files) := match rest with
    | "--version"::v::tail => (some (ascii v),tail)
    | _ => (none,rest)
  let input::libs := files | throw (IO.userError usage)
  let others ← libs.mapM fun (path : String) => IO.FS.readBinFile path
  let j ← IO.ofExcept (prepare (ascii name) version (← IO.FS.readBinFile input) others)
  match mode with
  | "-o" =>
    let b ← IO.ofExcept (link j)
    IO.FS.withFile path .writeNew fun f => f.write b
  | "--check" =>
    let _ ← IO.ofExcept (audit j (← IO.FS.readBinFile path))
    pure ()
  | _ => throw (IO.userError usage)
