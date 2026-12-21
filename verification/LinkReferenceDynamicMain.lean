import LinkReferenceDynamicData
import LinkReferenceDynamicCompareGot
import LinkReferenceDynamicTls
import LinkReferenceDynamicTlsConsumer
import LinkReferenceDynamicTlsLocal
import LinkReferenceDynamicLibc

/-! Only the command front end accesses files. -/
open LinkReference.Dynamic

private def usage := "usage: link-dynamic (-o|--check|--compare-plt|--compare-got|--compare-data) FILE " ++
  "[-z lazy|-z now] [-rpath DIRS] (-shared -soname NAME [--version NAME] | " ++
  "-pie --dynamic-linker PATH [--glibc [--rust-std LIBSTD]]) OBJECT [OBJECT | LIBRARY ...] [--runtime LIBRARY ...]"

private def publish (path : String) (b : ByteArray) (exe : Bool) : IO Unit := do
  IO.FS.withFile path .writeNew fun f => f.write b
  if exe then
    IO.setAccessRights path {user := {read := true, write := true, execution := true}}

def main (args : List String) : IO Unit := do
  let mode::path::opts := args | throw (IO.userError usage)
  let (now,opts) ← match opts with
    | "-z"::"now"::tail => pure (true,tail)
    | "-z"::"lazy"::tail => pure (false,tail)
    | "-z"::_ => throw (IO.userError usage)
    | _ => pure (false,opts)
  let (runpath,opts) := match opts with
    | "-rpath"::dirs::tail => (some (ascii dirs),tail)
    | _ => (none,opts)
  let (name,version,interp,files) ← match opts with
    | "-shared"::"-soname"::name::"--version"::v::tail =>
      pure (name,some (ascii v),none,tail)
    | "-shared"::"-soname"::name::tail => pure (name,none,none,tail)
    | "-pie"::"--dynamic-linker"::loader::tail => pure ("<main>",none,some (ascii loader),tail)
    | _ => throw (IO.userError usage)
  let (libc,files) := match files with
    | "--glibc"::tail => (true,tail)
    | _ => (false,files)
  let (rust,files) ← match files with
    | "--rust-std"::lib::tail =>
      unless libc do throw (IO.userError usage)
      pure (some (← IO.FS.readBinFile lib),tail)
    | _ => pure (none,files)
  let input::libs := files | throw (IO.userError usage)
  let (direct,runtime) ← match libs.splitOn "--runtime" with
    | [ds] => pure (ds,[])
    | [ds,r::rs] => pure (ds,r::rs)
    | _ => throw (IO.userError usage)
  let inputs ← direct.mapM fun (path : String) => IO.FS.readBinFile path
  let (more,others) := inputs.partition (fun b => Relr.Elf.number b 16 2 == 1)
  let extra ← runtime.mapM fun (path : String) => IO.FS.readBinFile path
  let obj ← IO.FS.readBinFile input
  if libc then
    unless more.isEmpty do throw (IO.userError "expected a single glibc input")
    let some loader := interp | throw (IO.userError usage)
    let x ← IO.ofExcept (Libc.prepare loader obj now rust runpath others extra)
    match mode with
    | "-o" => return ← publish path (← IO.ofExcept (Libc.link x)) true
    | "--check" =>
      let _ ← IO.ofExcept (Libc.audit x (← IO.FS.readBinFile path))
      return ()
    | _ => throw (IO.userError usage)
  let f ← IO.ofExcept (Relr.Elf.Objects.readInfoAs 8 1 obj)
  if TlsUse.isConsumer f then
    if !more.isEmpty || interp.isSome || version.isSome || !extra.isEmpty then
      throw (IO.userError "expected an unversioned shared TLS consumer with direct dependencies")
    let x ← IO.ofExcept (TlsUse.prepare (ascii name) obj f others now runpath)
    match mode with
    | "-o" => return ← publish path (← IO.ofExcept (TlsUse.link x)) false
    | "--check" =>
      let _ ← IO.ofExcept (TlsUse.audit x (← IO.FS.readBinFile path))
      return ()
    | _ => throw (IO.userError usage)
  if TlsLocal.selected f then
    if !more.isEmpty || interp.isSome || version.isSome || !others.isEmpty || !extra.isEmpty then
      throw (IO.userError "expected a local-dynamic library without explicit dependencies")
    let x ← IO.ofExcept (TlsLocal.prepare (ascii name) obj f now runpath)
    match mode with
    | "-o" => return ← publish path (← IO.ofExcept (TlsLocal.link x)) false
    | "--check" =>
      let _ ← IO.ofExcept (TlsLocal.audit x (← IO.FS.readBinFile path))
      return ()
    | _ => throw (IO.userError usage)
  let tls := Tls.isProvider f
  let j ← IO.ofExcept (if tls then do
      Relr.Elf.need (more.isEmpty && interp.isNone && version.isNone && runpath.isNone && others.isEmpty &&
        extra.isEmpty) "expected unversioned leaf TLS module"
      Tls.prepare (ascii name) obj f now
    else prepareMany (ascii name) version interp (obj::more) others extra now runpath)
  match mode with
  | "-o" =>
    let b ← IO.ofExcept (if tls then Tls.link j else link j)
    publish path b interp.isSome
  | "--compare-plt" =>
    let _ ← IO.ofExcept (Compare.compareWith j (← IO.FS.readBinFile path) Compare.observe)
    pure ()
  | "--compare-got" =>
    let _ ← IO.ofExcept (Compare.compareWith j (← IO.FS.readBinFile path) Compare.observeGot)
    pure ()
  | "--compare-data" =>
    let _ ← IO.ofExcept (Compare.compareWith j (← IO.FS.readBinFile path) Compare.observeData)
    pure ()
  | "--check" =>
    let image ← IO.FS.readBinFile path
    IO.ofExcept (if tls then (Tls.audit j image).map (fun _ => ())
      else (audit j image).map (fun _ => ()))
  | _ => throw (IO.userError usage)
