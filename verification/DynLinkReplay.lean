import IndexedList
import DynLinkImage
open Relr Relr.Dynamic Relr.Dynamic.Link

private def edit (b : ByteArray) (p : Nat) := b.set! p (b.get! p ^^^ 1)

private def test (dir : String) (entry : ByteArray) (line : String) :
    IO (Nat × Nat × Nat) := do
  let [name,lib,mode,base,why,u,w] := line.splitOn " " | throw (IO.userError "bad arguments")
  let some va := base.toNat? | throw (IO.userError "bad base")
  let c : Cmd := ⟨mode == "ld.lld",if va == 0 then none else some va,
    if u == "1" then [Flow.Input.string "s0"] else [],w == "1",why == "1",[]⟩
  let archive ← IO.FS.readBinFile (dir ++ "/" ++ lib)
  let x ← IO.ofExcept (input c entry archive)
  let disk ← IO.FS.readBinFile (dir ++ "/" ++ name)
  let (p,img,qs) ← IO.ofExcept (verify c x disk)
  unless qs.length == (if u == "1" then 12 else 11) && qs.length == p.files.flatten.length do
    throw (IO.userError "missing selected site")
  let tab ← IO.ofExcept (Portable.span img.src img.hdr false)
  let bad := [p.row.f,p.row.f+16,p.row.f+p.payload.length-1,tab.base,tab.base+8,tab.base+16,
    tab.base+tab.size-8]
  for off in bad do
    if let .ok _ := verify c x (edit disk off) then throw (IO.userError s!"accepted edit {off}")
  let some o := p.os.head? | throw (IO.userError "missing root")
  let r ← IO.ofExcept (Flow.Input.find o.headers ".rela.data.entry" 4)
  let _::ms ← IO.ofExcept (Archive.members archive (archive.size/60+1) 8)
    | throw (IO.userError "missing members")
  let some member := ms.find? (fun m => m.name == "x1.o/") | throw (IO.userError "missing x1")
  let obj ← IO.ofExcept (Gc.readUnit member.bytes 0 true)
  let a ← IO.ofExcept (Flow.Input.find obj.headers ".symtab" 2)
  let some (i,_) := obj.symbols.indexed.find? (fun e => e.2.name == Flow.Input.string "s1")
    | throw (IO.userError "missing s1")
  let badSrc := edit archive (member.offset+60+a.off+i*24+8)
  let badInputs := [← IO.ofExcept (input c (edit entry (r.off+16)) archive),
                    ← IO.ofExcept (input c entry badSrc)]
  for changed in badInputs do
    if let .ok _ := verify c changed disk then throw (IO.userError "accepted input change")
  return (p.os.length,qs.length,bad.length+badInputs.length)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected image directory")
  let entry ← IO.FS.readBinFile (dir ++ "/entry.o")
  let lines := (← IO.FS.readFile (dir ++ "/manifest")).trimAscii.toString.splitOn "\n"
  unless lines.length == 72 do throw (IO.userError "incomplete matrix")
  let mut units := 0
  let mut records := 0
  let mut rejected := 0
  for line in lines do
    try
      let (n,r,b) ← test dir entry line
      units := units+n
      records := records+r
      rejected := rejected+b
    catch e => throw (IO.userError s!"{line}: {e}")
  IO.println s!"Combined archive, GC, layout and relocation replay: {lines.length} links, {units} objects, {records} records and {rejected} rejected changes"
