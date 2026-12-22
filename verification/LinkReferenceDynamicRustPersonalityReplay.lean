import LinkReferenceDynamicRustPersonality
import LinkReferenceDynamicTlsStartup

/-! Decode the installed LSDAs of a Rust PIE and replay the
personality for every instruction offset and supported phase. -/
open LinkReference.Dynamic
open RuntimeCompare.Unwind (Source)
open RuntimeCompare.Unwind.RustPersonality (Reply respond inspect)

private def showReply : Reply → String
  | .fatalSearch => "fatal-search"
  | .fatalCleanup => "fatal-cleanup"
  | .resume => "resume"
  | .found => "found"
  | .install pad => s!"install-{pad}"

private def report (a : Source) (data : List Nat) : IO Unit := do
  let some t := (a.decode data).toOption | throw (IO.userError "undecodable Rust LSDA")
  unless a.language.rustStd && a.Valid t && data == a.data do
    throw (IO.userError "invalid loaded Rust LSDA")
  let size := a.body.row.span.size
  IO.println s!"table {a.body.lsda} {data.length} {size}"
  let b := RuntimeCompare.Unwind.array data
  for off in [:size] do
    let act := inspect b t off
    let reply := fun phase => showReply (respond phase act)
    IO.println s!"{off} {reply .search} {reply .cleanup} {reply .forced}"

def main (args : List String) : IO Unit := do
  match args with
  | ["--lsda",file,len] =>
    let some size := len.toNat? | throw (IO.userError "expected frame size")
    let data := (← IO.FS.readBinFile file).data.toList.map UInt8.toNat
    report ⟨.staticRust,0,0,⟨⟨⟨0,size⟩,0⟩,0,data,[],[]⟩⟩ data
  | [image,obj,library,dir] =>
    let rust ← IO.ofExcept (RustStd.read (← IO.FS.readBinFile library))
    let objects := [← IO.FS.readBinFile obj]
    let x ← IO.ofExcept (TlsStartup.ordinary (ascii "/lib64/ld-linux-x86-64.so.2")
      objects [] [] false (some (ascii dir)) {} (some rust))
    let cert ← IO.ofExcept (TlsStartup.audit x (← IO.FS.readBinFile image))
    for e in x.exceptions do
      for r in e.records do
        let a : Source := ⟨e.language,e.cie,e.slot,r⟩
        report a (a.loaded r.lsda (Relr.Dynamic.memory cert.tls.obj.src cert.tls.obj.dir))
  | _ => throw (IO.userError "expected PIE OBJECT LIBSTD LIBDIR or --lsda FILE SIZE")
