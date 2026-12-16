import DynHeadersAlloc
import DynWire
import DynPortable

open Relr.Dynamic Relr.Dynamic.Headers

private def verify (b : ByteArray) (a : Wire.Arch) (f : Features) (loads : Nat)
    (strip noSections : Bool) : Except String Unit := do
  let arch := Wire.layout a
  let w := arch.t.width
  let small := w == 4
  let u := Portable.uint b arch.t.be
  let h := ehdr small
  let n := count f loads
  let upper := reserve small n
  unless u 4 1 * 4 == w && u 5 1 == (if arch.t.be then 2 else 1) &&
      u 18 2 == arch.machine && u (24+w) w == phoff small n &&
      u (h-12) 2 == h && u (h-10) 2 == entsize small n && u (h-8) 2 == n &&
      normalCount n && upper ≤ b.size do throw "ELF header"
  let positions := (List.range n).map (offset small)
  let tags := positions.map (fun p => u p 4)
  unless tags == ordered f loads do throw s!"program types {tags}"
  let mut e := upper
  let mut covered := false
  for p in positions do
    let tag := u p 4
    let addr := u (p+2*w) w
    let off := u (p+w) w
    let sz := u (p+4*w) w
    if tag == 0 && u p (phdr small) != 0 then throw "spare"
    if tag == 1 then
      e := max e (off+sz)
      if !covered && off ≤ h && upper ≤ off + sz then
        covered := true
        if advertise f then
          unless off == 0 && u (h+w) w == h && u (h+2*w) w == addr+h &&
              u (h+4*w) w == upper-h && u (h+5*w) w == upper-h do throw "PT_PHDR"
  unless covered && e ≤ b.size do throw "uncovered table"
  if f.tls then
    let p := tlsSlot f loads
    unless u p 4 == 7 && u (p+4) 4 == 4 && u (p+32) 8 == 8 &&
        u (p+40) 8 == 33 && u (p+48) 8 == 32 && u (u (p+8) 8) 8 == 998 do throw "PT_TLS"
  let so := u (24+2*w) w
  let sn := u (h-4) 2
  let names := u (h-2) 2
  let pos := fun i => so + i * shdr small
  let kind := fun i => u (pos i+4) 4
  let index := fun i => u (pos i+8+2*w) w
  let size := fun i => u (pos i+8+3*w) w
  unless (sn == 0) == noSections && so + sn * shdr small ≤ b.size do throw "section count"
  let rows := List.range sn
  let sy := (rows.find? (fun i => kind i == 2)).getD 0
  let st := if sy == 0 then 0 else u (pos sy+8+4*w) 4
  let info := if sy == 0 then 0 else u (pos sy+12+4*w) 4
  let ordinary := rows.filter (fun i => i != 0 && i != sy && i != st && i != names)
  for i in ordinary do
    unless kind i == 8 do
      if index i < upper then throw "section overlaps header"
      e := max e (index i + size i)
  let t : Tail := ⟨small,noSections,strip,false,ordinary.length,info-1,
    size sy / sym small - info,size st-1,size names⟩
  unless so == t.shoff e && sn == t.shnum && t.total e == b.size do
    throw s!"allocation end {e}, shoff {so}/{t.shoff e}, size {b.size}/{t.total e}"
  unless noSections do
    unless u (h-6) 2 == shdr small && names < sn && kind names == 3 &&
        index names == t.namesAt e && (sy == 0) == strip do throw "section names"
    if t.tables then
      unless info > 0 && st < sn && kind st == 3 && size sy == t.symbols*sym small &&
          size st == t.strings && index sy == symStart e && index st == t.stringAt e do
        throw "symbol tables"

private def replay (path : String) (a : Wire.Arch) (f : Features) (loads : Nat)
    (strip noSections : Bool) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let test := fun data => verify data a f loads strip noSections
  if let .error reason := test b then throw (IO.userError s!"{path} {reason}")
  let w := (Wire.layout a).t.width
  let h := ehdr (w == 4)
  let points := [24+w,h-8,h-10,h,offset (w == 4) (count f loads-1),24+2*w] ++
    (if f.tls then [tlsSlot f loads+32] else [])
  for i in points do
    let bad := b.set! i (b[i]! ^^^ 1)
    if let .ok _ := test bad then throw (IO.userError s!"{path} accepted mutation {i}")
  if let .ok _ := test (b.push 0) then throw (IO.userError s!"{path} accepted extended file")

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected root")
  let mut n := 0
  for lld in [false,true] do
    let flavor := if lld then "ld.lld" else "ld.bfd"
    for a in Wire.all do
      if a == .Ppc64V1 && lld then continue
      let name := ((reprStr a).splitOn ".").getLast!
      let f : Features := {lld, dynamic := true,stack := true,spare := 2}
      replay s!"{root}/{name}-{flavor}.so" a f 2 false false
      n := n+1
    for s in ["static","pie","shared"] do
      for spare in [0,2,5] do
        let f : Features := {lld,spare,tls := true,notes := 1,stack := true,dynamic := s != "static",interp := s == "pie"}
        let loads := if s == "shared" && !lld then 4 else 3
        replay s!"{root}/{s}-{flavor}-{spare}" .X86_64 f loads (spare == 2) (spare == 5)
        n := n+1
  unless n == 59 do throw (IO.userError "missing native ELF coverage")
  IO.println s!"Checked {n} ELF program-header tables, allocation tails and file mutations"
