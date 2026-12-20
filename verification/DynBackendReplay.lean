import IndexedList
import DynBackend
open Relr Relr.Elf Relr.Dynamic Portable Backend Wire

private def verifyProbe (b : ByteArray) : IO Unit := do
  let mut n := 0
  for a in Wire.all do
    for lld in [false,true] do
      for i in [:8] do
        let p := 4096+i
        for k in (List.range 256) ++ [257,1027,0xffffffff,0x81234503,0x80000017] do
          let flags := [Backend.Mir.loader_type_site a k,Backend.Mir.typed_relative_site a lld k,
            Backend.Mir.got_address_site a k,Backend.Mir.tp_word a k,Backend.Mir.module_tls_word a k,
            Backend.Mir.relr_word_site a k,Backend.Mir.nopie_weak_words a lld,
            Backend.Mir.own_module_dynamic a lld (i==1) (i.testBit 1)]
          let m := flags.foldl (fun z x => 2*z + x.toNat) 0
          let r := route a {lld,pack:=true} {address:=p,offset:=i,kind:=k,addend:=0,sym:={},align:=8,subalign:=if i==2 then some 1 else none}
          let code := match r with
            | .typed => 0
            | .unaligned => 1
            | .ordinary => 2
            | .packed => 3
          let adjust := Backend.Mir.unaligned_type a lld p
          let atByte := n*10
          if m != number b atByte 1 || code != number b (atByte+1) 1 ||
              adjust (Backend.Mir.symbolic_type a k) != number b (atByte+2) 4 ||
              adjust k != number b (atByte+6) 4 then
            throw (IO.userError s!"backend mismatch {repr a} {lld} {i} {k}")
          n := n+1
  if b.size != n*10 then throw (IO.userError "wrong Rust result count")
  IO.println s!"Matched {n} Rust site classifications including signed-width, alignment and mode variants"

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def compareLink (a : Arch) (obj disk : ByteArray) : Except String (List Nat × List Nat) := do
  let t := (layout a).t
  let w := t.width
  let small := w == 4
  let stride := if small then 16 else 24
  let unit := if small then 256 else 2^32
  let u := uint obj t.be
  let sh := if small then 40 else 64
  let tab := u (24+2*w) w
  need (number obj 0 4 == 0x464c457f && u 16 2 == 1 && u 18 2 == (layout a).machine &&
    u 4 1 == w/4 && u 5 1 == (if t.be then 2 else 1) && tab+6*sh ≤ obj.size) "input identity"
  let sect := fun i => tab+i*sh
  let pos := fun i => u (sect i+8+2*w) w
  let len := fun i => u (sect i+8+3*w) w
  let align := u (sect 1+sh-2*w) w
  need (len 1 == 3*w && len 2 == 2*(layout a).step && len 3 == 4*stride &&
    u (sect 2+4) 4 == (if t.rel then 9 else 4) && u (sect 2+8+4*w) 4 == 3 &&
    u (sect 2+12+4*w) 4 == 1 && u (sect 3+8+4*w) 4 == 4 &&
    ([1,2,3,4].all fun i => pos i+len i ≤ obj.size)) "input table shape"
  let src : Source := ⟨disk,0,none⟩
  let image ← parseWith false src
  let span ← Portable.span src image.hdr false
  let [_,ext,slots] := image.raw | throw "wrong output symbols"
  need (image.hdr.arch == t && ext.name == chars "external" && ext.shndx == 0 &&
    slots.name == chars "slots" && slots.shndx > 0) "output symbol mismatch"
  let symbol := fun i => pos 3 + i*stride
  let shndx := fun i => u (symbol i + if small then 14 else 6) 2
  let info := fun i => u (symbol i + if small then 12 else 4) 1
  let val := fun i => u (symbol i+w) w
  let name := fun i => pos 4 + u (symbol i) 4
  need (info 1 == 1 && shndx 1 == 1 && info 2 == 17 && shndx 2 == 0 &&
    shndx 3 == 1 && val 3 == 0 &&
    Store.read (bytes obj) (name 2) 9 == ext.name ++ [0] &&
    Store.read (bytes obj) (name 3) 6 == slots.name ++ [0]) "input symbols"
  let mut ss := []
  let mut changes := []
  for i in [:2] do
    let p := pos 2+i*(layout a).step
    let off := u p w
    let idx := u (p+w) w / unit
    let raw := u (p+w) w % unit
    need (idx == i+1 && off+w ≤ len 1 && raw == t.absolute) "wrong input relocation"
    let ap := if t.rel || a == .Sh4 || a == .Sh4Be then pos 1+off else p+2*w
    let n := u ap w
    let x := if n ≥ 256^w/2 then Int.ofNat n - Int.ofNat (256^w) else Int.ofNat n
    let sym : Backend.Ref := {isGlobal:=info idx / 16 == 1,undef:=shndx idx == 0,dynamic:=shndx idx == 0,index:=1,value:=slots.value+val idx}
    ss := ss ++ [({address:=slots.value+off,offset:=off,kind:=raw,addend:=x,sym,align} : Site)]
    changes := changes ++ [p,p+w,ap]
  let files := runs a {} [ss]
  let rs := Order.inLane .relative files ++ Order.inLane .symbolic files
  let expected := Wire.data a rs
  need (rs.length == 2 && expected.length == span.size &&
    Store.read (bytes disk) span.base span.size == expected) "output records"
  let mut edits := []
  for (i,r) in rs.indexed do
    let implicitByte := if t.rel then
        (Mapping.mapRange image.hdr.dir.ss disk.size r.site w).getD disk.size
      else span.base+i*(layout a).step+2*w
    need (implicitByte+w ≤ disk.size && uint disk t.be implicitByte w == Wire.bits t r) "addend"
    edits := edits ++ [span.base+i*(layout a).step,span.base+i*(layout a).step+w,implicitByte]
  return (changes,edits)

private def flipByte (b : ByteArray) (p : Nat) := b.set! p (b[p]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected directory")
  verifyProbe (← IO.FS.readBinFile (path ++ "/results"))
  let mut n := 0
  for a in Wire.all do
    let name := (reprStr a).splitOn "." |>.getLast?.getD ""
    let obj ← IO.FS.readBinFile s!"{path}/{name}.o"
    let disk ← IO.FS.readBinFile s!"{path}/{name}.so"
    let (inputs,outputs) ← IO.ofExcept (compareLink a obj disk)
    for p in inputs do
      if let .ok _ := compareLink a (flipByte obj p) disk then throw (IO.userError "input mutation")
      n := n+1
    for p in outputs do
      if let .ok _ := compareLink a obj (flipByte disk p) then throw (IO.userError "output mutation")
      n := n+1
  IO.println s!"Verified 21 ET_REL to dynamic relocation tables and rejected {n} edited fields"
