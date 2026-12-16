import DynKernel

open Relr Relr.Dynamic Relr.Dynamic.Kernel Relr.Mapping Relr.Elf

def verifyExecution (file obs : ByteArray) : Except String Nat := do
  let ty := number file 16 2
  let bias := number obs 0 8
  need (file.size ≥ 64 && number file 0 4 == 0x464c457f && number file 4 3 == 0x010102 &&
    number file 18 2 == 62 && number file 54 2 == 56 && offset bias == 0 &&
    ((ty == 2 && bias == 0) || (ty == 3 && bias > 0))) "wrong image or bias"
  let ss := Dir.headers file
  let ls := loads ss
  need (layoutOk ss file.size && !(ss.any fun s => s.kind == 3) &&
    noAlias ss bias && decide ls.Nodup && !ls.isEmpty) "not a standalone page layout"
  let image := schedule bias (bytes file) ls (fun _ => none)
  let mut pos := 8
  for s in ls do
    need (offset s.vaddr == offset s.offset && bias+s.vaddr+s.memsz < 2^63 &&
      pos+s.memsz ≤ obs.size) "invalid mapping geometry"
    for i in [:s.memsz] do
      let a := s.vaddr+i
      let some v := image (bias+a) | throw "missing VM byte"
      if v != bytes obs (pos+i) then throw s!"kernel mismatch at {a}"
    pos := pos + s.memsz
  if pos != obs.size then throw "trailing VM data"
  return pos-8

def main (args : List String) : IO Unit := do
  unless args.length == 8 do throw (IO.userError "incomplete kernel fixtures")
  let mut total := 0
  for path in args do
    let file ← IO.FS.readBinFile path
    let obs ← IO.FS.readBinFile (path ++ ".live")
    total := total + (← IO.ofExcept (verifyExecution file obs))
    for i in [8,obs.size-1] do
      let bad := obs.set! i (obs.get! i ^^^ 1)
      if (verifyExecution file bad).toOption.isSome then
        throw (IO.userError "undetected file or BSS corruption")
  IO.println s!"Checked {total} resident bytes over eight real execve loads and rejected 16 mutations"
