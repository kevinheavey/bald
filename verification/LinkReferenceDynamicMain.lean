import LinkReferenceDynamicTls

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
  let obj ← IO.FS.readBinFile input
  let f ← IO.ofExcept (Relr.Elf.Objects.readInfoAs 8 1 obj)
  let tls := Tls.isProvider f
  let j ← IO.ofExcept (if tls then do
      Relr.Elf.need (version.isNone && others.isEmpty) "expected unversioned leaf TLS module"
      Tls.prepare (ascii name) obj f
    else prepare (ascii name) version obj others)
  match mode with
  | "-o" =>
    let b ← IO.ofExcept (if tls then Tls.link j else link j)
    IO.FS.withFile path .writeNew fun f => f.write b
  | "--check" =>
    let image ← IO.FS.readBinFile path
    IO.ofExcept (if tls then (Tls.audit j image).map (fun _ => ())
      else (audit j image).map (fun _ => ()))
  | _ => throw (IO.userError usage)
