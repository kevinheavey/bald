import DynVariantImage
open Relr Relr.Dynamic Variant Flow.Input Elf

private def edit (b : ByteArray) (p : Nat) := b.set! p (b.get! p ^^^ 1)

/-- The second input contributes a run of PLT32 calls, each to a distinct
import following the TLS names. Recheck their physical PLT bundles, including
the JUMP_SLOT records preceding GNU's retained descriptors. -/
private def calls {cfg : Runtime.Config} (r : Variant.Result cfg) (m : Mode)
    (src disk : ByteArray) : Except String Unit := do
  let o ← readObject src
  let l := r.maps
  let v : PltX86.Bases := ⟨l.code.addr,l.code.addr,l.gotPlt.addr,l.relPlt.addr⟩
  let f : PltX86.Bases := ⟨l.code.off,l.code.off,l.gotPlt.off,l.relPlt.off⟩
  let start := (Variant.pass r.uses).imports.length+1
  let ids := (List.range m.jumps).map (fun i => start+i)
  need (o.text.size == 5*m.jumps && o.rela.size == 24*m.jumps &&
    PltX86.accept v f (Elf.bytes disk) l.dynAddr false false ids)
    "ordinary PLT prefix mismatch"
  let mut names := []
  for i in [:m.jumps] do
    let rel := relAt src o.rela i
    let sym := o.syms.off+24*rel.sym
    need (rel.offset == 5*i+1 && rel.kind == 4 && rel.addend == 2^64-4 &&
      Elf.number src (o.text.off+5*i) 5 == 232 &&
      rel.sym != 0 && (rel.sym+1)*24 ≤ o.syms.size &&
      Elf.number src (sym+4) 4 == 16 && Elf.number src (sym+8) 8 == 0)
      "expected ordinary imported PLT32 call"
    let name ← Dir.nameAt src o.names.table (Elf.number src sym 4)
    need (!name.isEmpty && !names.contains name &&
      r.file.root.raw[start+i]? == some ⟨name,16,0,0,0⟩) "wrong jump symbol"
    names := name::names
    let ins := l.base.text.off+l.base.text.size+5*i
    let next := l.base.text.addr+l.base.text.size+5*i+5
    let target := PltX86.entryPC v i false
    need (Elf.number disk ins 1 == 232 &&
      Elf.number disk (ins+1) 4 == PltX86.disp target next &&
      PltX86.rip next (Elf.number disk (ins+1) 4) == target) "PLT32 target mismatch"

private def replay (dir line : String) : IO (List Nat) := do
  let [path,lazy,jumps] := line.splitOn " " | throw (IO.userError "bad case")
  let mode : Mode := ⟨lazy == "1",jumps.toNat?.getD 0⟩
  let root := dir ++ "/" ++ path
  let input ← IO.FS.readBinFile (root ++ "/root.o")
  let disk ← IO.FS.readBinFile (root ++ "/root.so")
  let lib ← IO.FS.readBinFile (root ++ "/data.so")
  let cfg : Runtime.Config := ⟨if mode.lazy then .lazy else .now,false,fun _ _ => 0,0x1000000,
                              fun _ => some (1,4096),888⟩
  let libs : List Source := [⟨lib,0x7000000,none⟩]
  let check := fun a b => Variant.verify mode a b cfg libs true
  let r ← IO.ofExcept ((check input disk).mapError fun e => line ++ ": " ++ e)
  let b := r.maps.base
  if mode.jumps != 0 then
    let obj ← IO.FS.readBinFile (root ++ "/calls.o")
    let _ ← IO.ofExcept (calls r mode obj disk)
    let o ← IO.ofExcept (readObject obj)
    if let .ok _ := calls r mode (edit obj (o.rela.off+8)) disk then
      throw (IO.userError "accepted PLT32 input edit")
    if let .ok _ := calls r mode obj (edit disk (b.text.off+b.text.size+1)) then
      throw (IO.userError "accepted PLT32 output edit")
  if b.rela.size != 0 then
    let _ ← IO.ofExcept (Variant.verify mode input disk cfg libs false)
  let some u := r.uses.find? (fun x => (resolved r.uses x).2)
    | throw (IO.userError "no retained descriptor")
  let k := resolved r.uses u
  let site := (r.maps.chosen mode true).got.off + (Variant.assign mode r.uses k).slot
  let offset := r.maps.relPlt.off+24*mode.jumps
  let mut probes := [offset+8,site+8]
  let mut objectTests := []
  if r.uses.length < 20 then
    probes := probes ++ [site,offset,offset+12,offset+16,b.got.off,b.text.off+u.field,
      b.text.off+u.field+8,b.imports.off+24,b.strings.off+1]
    objectTests := [r.obj.rela.off+8,r.obj.rela.off+r.obj.rela.size-8,r.obj.text.off+u.field-2]
    if mode.lazy then probes := (r.maps.code.off+stubOff mode+12)::probes
    if mode.jumps != 0 then probes := (offset-16)::probes
    if b.rela.size != 0 then probes := (b.rela.off+b.rela.size-16)::probes
  for p in probes do
    if let .ok _ := check input (edit disk p) then throw (IO.userError s!"accepted change to {p}")
  for p in objectTests do
    if let .ok _ := check (edit input p) disk then throw (IO.userError s!"accepted object edit {p}")
  if let .ok _ := Variant.verify {mode with lazy := !mode.lazy} input disk cfg libs true then
    throw (IO.userError "accepted different binding")
  return [r.obj.rela.size/24,r.uses.length,(lane r.uses true).length,(lane r.uses false).length,
          mode.jumps,probes.length+objectTests.length+1,if mode.jumps != 0 then 2 else 0]

def main (args : List String) : IO Unit := do
  let dir::rest := args | throw (IO.userError "missing directory")
  let lines := (← IO.FS.readFile (dir++"/tls")).trimAscii.toString.splitOn "\n"
  let rows ← lines.mapM (replay dir)
  let total := fun (i : Nat) => rows.foldl (fun n row => n + row[i]?.getD 0) 0
  let counts := if rest == ["stress"] then [976,584,104,188] else [336,200,40,60]
  unless lines.length == 16 && ([0,1,2,3,4,5,6].map total) == counts ++ [16,212,16] do
    throw (IO.userError "GNU TLS coverage changed")
  IO.println s!"GNU TLS: {lines.length} links, {total 0} input relocations, {total 1} uses, {total 2} TLSDESC, {total 3} TPOFF64, {total 4} JUMP_SLOT, {total 5} changes and {total 6} PLT32 changes rejected"
