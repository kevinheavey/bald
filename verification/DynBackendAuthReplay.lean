import IndexedList
import DynBackendAuth
open Relr Relr.Dynamic Backend Backend.Auth Portable Elf

private def probe (b : ByteArray) : IO Unit := do
  let mut i := 0
  for k in [Kind.relative,.symbolic,.absolute,.ifunc,.null] do
    for addr in [4096,4097,4098] do
      for align in [0,1,2,8] do
        for x in [(0:Int),1,-1,-(2^31),2^31-1,-(2^31)-1,2^31,-(2^63),2^63-1] do
          for active in [false,true] do
            let r : Candidate := ⟨k,addr,7,x,0xa123456789abcdef,align,false⟩
            let info := ((remaining active r).map Wire.Record.info).getD 0
            if number b i 8 != info || number b (i+8) 1 != (compress active {r with got := true}).toNat then
              throw (IO.userError s!"AUTH classification {i}")
            i := i+9
  for fallback in [false,true] do
    for prior in [:5] do
      for n in [:5] do
        for available in [0,8,16,24,32] do
          let (h,ok) := retry ⟨available,prior,fallback⟩ (n*8) n
          if Store.read (bytes b) i 4 != [h.bytes,h.count,h.fallback.toNat,ok.toNat] then
            throw (IO.userError s!"AUTH relayout {i}")
          i := i+4
  for mask in [:16] do
    let pairs := [(7,17),(7,17),(7,20),(5,4)].indexed.filterMap fun (j,p) =>
      if mask.testBit j then some p else none
    if number b i 1 != (pointer pairs 7).getD 0 then throw (IO.userError "canonical resolver")
    i := i+1
  if i != b.size then throw (IO.userError "AUTH probes truncated")

private def check (be pack got : Bool) (obj b : ByteArray) : Except String (List Nat) := do
  let src : Source := ⟨b,0,none⟩
  let h ← header src
  let t := h.arch
  let a := if be then Wire.Arch.Aarch64Be else .Aarch64
  need (t == (Wire.layout a).t) "wrong AUTH target"
  let (_,count) ← extent src h
  let slots ← readSlots b h count
  let [_,ext,host] ← Portable.readSymbols src h count slots.render | throw "bad AUTH symbols"
  need (host.name == [115,108,111,116,115] && ext.name == [101,120,116,101,114,110,97,108] &&
    ext.shndx == 0 && host.shndx > 0) "wrong AUTH names"
  let pin := uint obj be
  let u := uint b be
  let op := if got then 588 else 580
  need (pin 16 2 == 1 && pin 18 2 == 183 && pin 96 8 == 2^32+op &&
    pin 120 8 == 2*2^32+op && pin 88 8 == 0 && pin 112 8 == 8) "wrong AUTH inputs"
  let some pos := Mapping.mapRange h.dir.ss b.size host.value 16 | throw "unmapped AUTH data"
  let site ← if got then do
      let instruction := uint b false pos 4
      let imm := instruction / 32 % 2^19
      let site := host.value + 4 * imm
      let site := if imm < 2^18 then site else site - 2^21
      need (uint obj false 64 4 == 0x58000000 && uint obj false 72 4 == 0x58000000 &&
        instruction / 2^24 == 0x58 && instruction % 32 == 0 &&
        uint b false (pos+8) 4 == instruction) "wrong AUTH GOT loads"
      pure site
    else pure host.value
  let some place := Mapping.mapRange h.dir.ss b.size site 16 | throw "unmapped AUTH slots"
  let localSite : Site := { address:=site,offset:=0,kind:=op,addend:=Int.ofNat (pin 104 8)
                            align:=8,sym:={value:=host.value+pin 168 8} }
  let importSite : Site := { address:=site+8,offset:=8,kind:=op,addend:=Int.ofNat (pin 128 8)
                             align:=8,sym:={index:=1} }
  let localRow := if got then fromGot {defn:=.section} localSite true (pin 164 1 == 2) []
    else fromData {defn:=.section} localSite (pin 64 8) true []
  let importRow := if got then fromGot {defn:=.dynamic,bound:=true} importSite true (pin 188 1 == 18) []
    else fromData {defn:=.dynamic,global:=true} importSite (pin 72 8) true []
  let used := compress pack localRow
  let ts := h.dir.ts
  let span ← Portable.span src h false
  let rs := [localRow,importRow].filterMap (remaining pack)
  let payload := Wire.data a rs
  need (span.size == payload.length && Store.read (bytes b) span.base span.size == payload &&
    u place 8 == word pack localRow && u (place+8) 8 == word pack importRow) "AUTH bytes"
  let edits := (if got then [pos+1,pos+9] else []) ++ [place,place+7,place+8,place+15,span.base,span.base+8,span.base+16]
  if used then
    let some address := ts.lookup 0x70000012 | throw "missing AUTH RELR"
    let some off := Mapping.mapRange h.dir.ss b.size address 8 | throw "bad table"
    need (ts.lookup 0x70000011 == some 8 && ts.lookup 0x70000013 == some 8 &&
      u off 8 == site) "wrong AUTH RELR"
    return off::edits
  need ([0x70000011,0x70000012,0x70000013].all fun tag => (ts.lookup tag).isNone) "extra AUTH RELR"
  return edits ++ [span.base+24,span.base+32,span.base+40]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  probe (← IO.FS.readBinFile (dir ++ "/probe.dat"))
  let mut n := 0
  for be in [false,true] do
    for mode in [:2] do
      for pack in [false,true] do
        for sign in [:4] do
          let path := s!"{dir}/{be.toNat}{mode}{pack.toNat}{sign}"
          let obj ← IO.FS.readBinFile (path ++ ".o")
          let b ← IO.FS.readBinFile (path ++ ".so")
          let positions ← IO.ofExcept (check be pack (sign ≥ 2) obj b)
          for p in positions do
            if let .ok _ := check be pack (sign ≥ 2) obj (b.set! p (b[p]! ^^^ 1)) then
              throw (IO.userError "accepted AUTH mutation")
            n := n+1
  IO.println s!"AArch64 AUTH: 1080 Rust selections, 250 retries, 16 alias sets, 32 links, {n} rejected edits"
