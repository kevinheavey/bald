import LinkReferenceDynamicLibcObjects
import LinkReferenceDynamicCatch

/-! Replay a C++ class handler against the descriptors and type table
of an audited glibc PIE. The native personality runs independently. -/
open LinkReference.Dynamic

def main (args : List String) : IO Unit := do
  let image::thrower::catcher::handler::sources := args
    | throw (IO.userError "expected PIE THROW.o CATCH.o HANDLER THROWN...")
  let objects ← [thrower,catcher].mapM fun (file : String) => IO.FS.readBinFile file
  let x ← IO.ofExcept (Libc.ordinary (ascii "/lib64/ld-linux-x86-64.so.2") objects [] [] false none)
  let _ ← IO.ofExcept (Libc.audit x (← IO.FS.readBinFile image))
  let name := ascii handler
  unless !sources.isEmpty && !Cxx.imported name && x.exceptions.any (fun e =>
      e.records.any fun r => r.types.any (·.name == name)) do
    throw (IO.userError "missing typed handler or thrown types")
  for source in sources do
    let some selected := Rtti.conversion x.classes (ascii source) name
      | throw (IO.userError "incomplete class graph")
    IO.println (if selected.isSome then "match" else "skip")
