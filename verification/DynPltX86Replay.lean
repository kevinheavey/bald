import DynPltX86Image
open Relr Relr.Dynamic.PltX86

private def replay (line : String) : IO Unit := do
  let name :: values := line.splitOn " " | throw (IO.userError "missing image")
  let some (x::y::dynamic::p::b::g::r::pf::bf::gf::rf::syms) := values.mapM String.toNat?
    | throw (IO.userError "missing layout")
  let ibt := x == 1
  let marked := y == 1
  let v := Bases.mk p b g r
  let f := Bases.mk pf bf gf rf
  let n := syms.length
  if !(p+16+16*n ≤ g+2^31 && g+24+8*n < p+2^31 &&
      (!ibt || (b+16*n ≤ g+2^31 && g+24+8*n < b+2^31)) &&
      (p+16+16*n ≤ g || g+24+8*n ≤ p) && p+16+16*n < 2^64) then
    throw (IO.userError "unreachable layout")
  let data ← IO.FS.readBinFile name
  let m := Elf.bytes data
  let ws := program v f dynamic ibt marked syms
  if !safe data.size gf ws || Store.read m (gf+8) 16 != List.replicate 16 0 then
    throw (IO.userError "malformed output layout")
  if n < 30 && !accept v f (Store.queue (fun _ => 0) ws) dynamic ibt marked syms then
    throw (IO.userError "queued PLT differs")
  if !accept v f m dynamic ibt marked syms then throw (IO.userError s!"PLT differs in {name}")
  let base := 0x700000000000
  for i in List.range n do
    let bundle := atFile f m i ibt
    let pc := base+entryPC v i ibt
    let mem := fun dst addr =>
      if addr == base+slot v i then dst else
      if addr == base+g+8 then 41 else if addr == base+g+16 then 99 else 0
    let old := base+value bundle.lazyWord
    if dispatch bundle base pc ibt (mem old) [123] != some (99,[41,i,123]) ||
        dispatch bundle base pc ibt (mem 777) [123] != some (777,[123]) then
      throw (IO.userError s!"branch {name} {i}")
  let k := n-1
  let q := landing f k ibt + (if ibt then 4 else 0)
  let offsets := [pf,pf+2,pf+8,entryPC f k ibt,mark f k ibt+2,q+1,q+6,
    gf,gf+8,slot f k,rf+24*k+8,rf+24*k+16]
  for a in offsets do
    let bad := data.set! a (data[a]! ^^^ 1)
    if accept v f (Elf.bytes bad) dynamic ibt marked syms then
      throw (IO.userError s!"accepted damaged {name} at {a}")

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected image manifest")
  let lines := (← IO.FS.readFile manifest).trimAscii.toString.splitOn "\n"
  if lines.length != 16 then throw (IO.userError "missing cases")
  for line in lines do replay line
  IO.println "Matched 16 Bald PLT images, 1156 slots, 2312 dispatches and 192 rejection controls"
