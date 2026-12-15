import DynTlsUse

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
  let gnu := path.endsWith "bfd"
  let check := fun a b => Repeated.verify gnu a b cfg libs
  let result ← IO.ofExcept (check input disk)
  let o := result.source
  let l := result.layout
  let us := result.inputUses
  let p := Repeated.arrange gnu l.shared us
  let some u := us.getLast? | throw (IO.userError "empty TLS fixture")
  ensure (us.length > p.imports.length && us.length > p.slots.length)
    "expected reusable TLS slot"
  let relaxed := us.filter fun v => v.desc && !(Repeated.key gnu l.shared us v).2
  let mixed := l.shared && us.any fun x => us.any fun y => x.name == y.name && x.desc != y.desc
  if mixed then
    ensure ((Repeated.verify (!gnu) input disk cfg libs).toOption.isNone)
      "accepted wrong TLS merge policy"
  let badInput := [o.rela.off+o.rela.size-24+8,o.rela.off+o.rela.size-24+12,
    o.rela.off+o.rela.size-24+16,o.text.off+u.field-2,o.text.off+u.field]
  let badDisk := [l.imports.off+24,l.strings.off+1,l.text.off+u.field,l.text.off+u.field-2,
    l.got.off+l.got.size-1,l.rela.off+l.rela.size-24,l.rela.off+l.rela.size-24+8,
    l.rela.off+l.rela.size-24+12,l.rela.off+l.rela.size-1]
  let badDisk := match (us.filter Use.desc).getLast? with
    | some d => (l.text.off+d.field+8) :: (l.text.off+d.field-2) :: badDisk
    | none => badDisk
  for q in badInput do
    ensure ((check (edit input q) disk).toOption.isNone) s!"accepted object edit at {q}"
  for q in badDisk do
    ensure ((check input (edit disk q)).toOption.isNone) s!"accepted output edit at {q}"
  return [o.rela.size/24,us.length,p.imports.length,p.slots.length,relaxed.length,
    badInput.length+badDisk.length,if mixed then 1 else 0]

def main (args : List String) : IO Unit := do
  let rows ← args.mapM replay
  let total := fun (i : Nat) => rows.foldl (fun n row => n + row[i]?.getD 0) 0
  ensure (rows.length == 22 && total 0 == 1519 && total 1 == 1203 && total 2 == 595 &&
    total 3 == 696 && total 4 == 208 && total 5 == 346 && total 6 == 11)
    "repeated TLS coverage changed"
  IO.println s!"Repeated TLS: {total 0} input relocations, {total 1} uses, {total 2} names, {total 3} slots, {total 4} relaxations, {total 5} rejected edits, {total 6} rejected policy changes"
