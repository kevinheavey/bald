import DynFlowInput
open Relr Relr.Dynamic Flow.Input

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def edit (b : ByteArray) (p : Nat) := b.set! p (b.get! p ^^^ 1)

private def replay (path : String) : IO (List Nat) := do
  let input ← IO.FS.readBinFile (path ++ "/root.o")
  let disk ← IO.FS.readBinFile (path ++ "/root.so")
  let lib ← IO.FS.readBinFile (path ++ "/data.so")
  let cfg : Runtime.Config := ⟨.now,false,fun _ _ => 0,0x1000000,fun _ => some (1,4096),888⟩
  let libs : List Source := [⟨lib,0x7000000,none⟩]
  let result ← IO.ofExcept (verify input disk cfg libs)
  let o := result.source
  let l := result.layout
  let some u := result.inputUses.head? | throw (IO.userError "empty TLS fixture")
  let symbol := o.syms.off + 24*u.index
  let name := o.names.off + Elf.number input symbol 4
  let counts := (result.inputUses.filter Use.desc).length
  let badInput := [16,18,Elf.number input 40 8 + o.rela.idx*64 + 40,
    o.rela.off,o.rela.off+8,o.rela.off+12,o.rela.off+16,
    symbol+4,symbol+6,name,o.text.off+u.field-2,o.text.off+u.field]
  let badInput := match result.inputUses.find? Use.desc with
    | some d => (o.text.off+d.field+8) :: (o.rela.off+2*24+8) :: badInput
    | none => badInput
  let badDisk := [l.imports.off+24,l.imports.off+28,l.strings.off+1,l.text.off+u.field,l.text.off+u.field-2,l.got.off,l.rela.off+l.first*24+8,
    l.rela.off+l.first*24+12,l.rela.off+l.rela.size-1,Elf.number disk 40 8 + 64*l.got.idx + 16]
  let badDisk := match result.inputUses.find? Use.desc with
    | some d => (l.text.off+d.field+8) :: (l.text.off+d.field-2) :: badDisk
    | none => badDisk
  for p in badInput do
    ensure ((verify (edit input p) disk cfg libs).toOption.isNone) s!"accepted object edit at {p}"
  for p in badDisk do
    ensure ((verify input (edit disk p) cfg libs).toOption.isNone) s!"accepted output edit at {p}"
  return [o.rela.size/24,result.inputUses.length,if l.shared then 0 else counts,
    badInput.length+badDisk.length]

def main (args : List String) : IO Unit := do
  let rows ← args.mapM replay
  let total := fun (i : Nat) => rows.foldl (fun n row => n + row[i]?.getD 0) 0
  ensure (args.length == 8 && total 0 == 401 && total 1 == 333 && total 2 == 34)
    "ET_REL coverage changed"
  IO.println s!"ET_REL TLS: {total 0} input relocations, {total 1} assigned slots, {total 2} relaxations, {total 3} rejected mutations"
