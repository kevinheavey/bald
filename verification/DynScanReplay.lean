import DynScanImage
open Relr Relr.Dynamic Relr.Dynamic.Scan Wire Elf Portable

private def edit (b : ByteArray) (p : Nat) := b.set! p (b.get! p ^^^ 1)

private def one (dir : String) (a : Arch) (mix : Nat) (mode : String) : IO (Nat × Nat) := do
  let arch := (reprStr a).splitOn "." |>.getLast?.getD ""
  let src ← IO.FS.readBinFile s!"{dir}/{arch}-{mix}.o"
  let disk ← IO.FS.readBinFile s!"{dir}/{arch}-{mix}-{mode}.so"
  let lld := mode != "gnu"
  let command : Command := ⟨a,⟨lld,mode != "nocomb",false,if lld then .pool else .joined⟩,0x200000,0x400000⟩
  let (p,img,qs) ← IO.ofExcept (verify command src disk)
  unless p.groups.length == 6+6*mix && p.frame.slots.length == 3*mix &&
      qs.length == 6+3*mix do throw (IO.userError "unexpected number of demands")
  let tab ← IO.ofExcept (span img.src img.hdr false)
  let t := (layout a).t
  let some r := (rows p.obj).head? | throw (IO.userError "missing first relocation")
  let first := tab.base
  let last := tab.base+(qs.length-1)*(layout a).step
  let mut inputs := [r.pos,r.pos+t.width,r.addendPos]
  if mix != 0 then
    let some got := (rows p.obj)[6]? | throw (IO.userError "missing GOT")
    inputs := (got.pos+t.width)::inputs
  for pos in inputs do
    if let .ok _ := verify command (edit src pos) disk then throw (IO.userError s!"accepted input edit {pos}")
  let some actual := (output a command.mode (Link.symbols img) p.table).head?
    | throw (IO.userError "missing output")
  let ap := if t.rel then
      (Mapping.mapRange img.hdr.dir.ss disk.size actual.site t.width).getD disk.size
    else first+2*t.width
  let mut edits := [first,ap,last+t.width]
  if mix != 0 then edits := (first+2*(layout a).step)::edits
  for pos in edits do
    if let .ok _ := verify command src (edit disk pos) then throw (IO.userError s!"accepted output edit {pos}")
  return (qs.length,inputs.length+edits.length)

private def synthetic (dir : String) (lld : Bool) : IO Unit := do
  let mode : Order.Mode := ⟨lld,true,false,if lld then .pool else .joined⟩
  let flavor := if lld then "ld.lld" else "ld.bfd"
  let copy : Frame := {copies := [⟨0x600000,1,false⟩,⟨0x600000,2,true⟩]}
  let ifunc : Frame := {igot := if lld then 0x204000 else 0x202000, inDyn := true, resolvers := [0x200000,0x200001]}
  for (name,f,want,bad) in [("copy",copy,1,{copy with aliases := [⟨0,2,true⟩]}),
      ("ifunc",ifunc,2,{ifunc with resolvers := ifunc.resolvers.reverse})] do
    let disk ← IO.FS.readBinFile s!"{dir}/{name}-{flavor}"
    let img ← IO.ofExcept (Parity.parseObject ⟨disk,0,none⟩)
    let checkTable := fun frame => compareTable .X86_64 mode img (pool .X86_64 frame [] false)
    let qs ← IO.ofExcept (checkTable f)
    unless qs.length == want do throw (IO.userError "wrong synthetic count")
    if let .ok _ := checkTable bad then throw (IO.userError "accepted changed producer")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  let classes ← IO.FS.readBinFile s!"{dir}/rclass"
  unless classes.size == 8192 do throw (IO.userError "short x86-64 class table")
  for i in [:32] do
    let bit := i.testBit
    for k in [:256] do
      let want := xClass (bit 4) (bit 3) (bit 2) (bit 1) (bit 0) k
      unless (classes.get! (256*i+k)).toNat == want do
        throw (IO.userError s!"bad x86-64 class byte for options {i} opcode {k}")
  IO.println "Matched 8192 production x86-64 class bytes"
  let mut links := 0
  let mut records := 0
  let mut mutations := 0
  for a in Wire.all do
    for mix in [0,1] do
      for mode in ["gnu","lld","nocomb"] do
        if a == .Ppc64V1 && mode != "gnu" then continue
        try
          let (count,edits) ← one dir a mix mode
          links := links+1
          records := records+count
          mutations := mutations+edits
        catch e => IO.println s!"{repr a} {mix} {mode}: {e}"
  IO.println s!"Scanned {links} links, {records} ordered records and rejected {mutations} changes"
  unless links == 122 do throw (IO.userError "incomplete scan matrix")
  for lld in [false,true] do synthetic dir lld
  IO.println "Matched COPY alias and paired IFUNC streams for GNU and LLD"
