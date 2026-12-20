import IndexedList
import DynOrder
open Relr Relr.Dynamic Relr.Dynamic.Order Relr.Dynamic.Wire Relr.Dynamic.Portable Relr.Elf

private def synthetic (a : Arch) (i : Nat) : Record :=
  let l := layout a
  let kind := if i%7 == 0 then l.codes.irel
              else if i%7 == 1 && l.t.width == 8 then 1044
              else if i%7 == 2 then l.t.relative
              else l.t.absolute
  let sym := if i%7 == 2 then 0 else i%6
  ⟨(i*19%13)*8, sym * 2^32 + kind, i⟩

private def guardCode (start count step actual : Nat) :=
  match checkEnd start count step actual with
  | none => 0
  | some .multiply => 1
  | some .addition => 2
  | some .wrongEnd => 3

private def rust (b : ByteArray) : Except String Unit := do
  let syms := [(0,0),(1,1),(10,0),(10,1),(10,0xfff1)]
  let mut atByte := 0
  for a in all do
    let step := (layout a).step
    let rows := (List.range 55).map (synthetic a)
    for lld in [false,true] do
      for combine in [false,true] do
        let m : Mode := ⟨lld,combine,true,.pool⟩
        for r in rows do
          need (fromStage a m syms (staged a r) == some (key a m syms r)) "key mismatch"
        let expected := data a (reorder a m syms rows)
        need (Store.read (bytes b) atByte (55*step) == expected)
          s!"Rust order disagrees {repr a} {lld} {combine}"
        atByte := atByte + 55*step
    for (start,count,actual) in [(24,55,24+step*55),(10,55,10+step*54),
        (12,2^64-1,99),(2^64-1,1,0),(0,0,0)] do
      need (bytes b atByte == guardCode start count step actual) "coverage guard mismatch"
      atByte := atByte+1
  need (atByte == b.size) "missing or trailing observations"

private def lookup (o : Image) (s : String) : Except String (Nat × DynSym) := do
  let [hit] := o.raw.indexed.filter (fun e => e.2.name == s.toUTF8.data.toList.map UInt8.toNat)
    | throw s!"nonunique fixture symbol {s}"
  return hit

private def build (a : Arch) (o : Image) : Except String Pool := do
  let t := (layout a).t
  let w := t.width
  let mut fs : Runs := []
  for (i,ext) in ["c","a","b","a","c","b"].indexed do
    let (_,sym) ← lookup o s!"slot{i}"
    let (d,imported) ← lookup o s!"extern_{ext}"
    need (sym.shndx != 0 && imported.shndx == 0 && d != 0) "wrong symbol role"
    let addr := sym.value
    fs := fs ++ [[(.relative,⟨addr,t.relative,Int.ofNat (addr+2*w+3)⟩),
                  (.symbolic,⟨addr+w,d*2^32+t.absolute,-7⟩)]]
  return {files := fs}

private def linked (a : Arch) (m : Mode) (b : ByteArray) : Except String Unit := do
  let o ← Parity.parseObject ⟨b,0,none⟩
  need (o.hdr.arch == (layout a).t) "unexpected ABI"
  let tab ← span o.src o.hdr false
  let p ← build a o
  let syms := o.raw.map (fun s => (s.info%16,s.shndx))
  let result := reorder a m syms p.records
  let expected := data a result
  let step := (layout a).step
  need (tab.size == 12*step && tab.relCount == (if m.combine then 6 else 0)) "wrong prefix"
  need ((checkEnd tab.base 6 step (tab.base+step*p.relatives.length)).isNone) "reservation"
  let accepts := fun file => Store.read (bytes file) tab.base tab.size == expected
  need (accepts b) "ordered dynamic records differ"
  let requests ← Parity.requests o false
  need (requests.length == result.length) "missing request"
  for (i,r) in result.indexed do
    let some q := requests[i]? | throw "missing dynamic request"
    need (q.ordinal == i && q.row.site == r.site && q.index == r.info / 2^32 &&
      q.row.raw == r.info % 2^32) "decoded order"
  for (left,right) in [(0,1),(5,6),(6,7),(10,11)] do
    let mut bad := b
    for j in [:step] do
      let x := tab.base+step*left+j
      let y := tab.base+step*right+j
      bad := (bad.set! x (b.get! y)).set! y (b.get! x)
    need (!accepts bad) "accepted permuted image"

private def choices (b : ByteArray) (lld : Bool) : Except String Unit := do
  let o ← Parity.parseObject ⟨b,0,none⟩
  let tab ← span o.src o.hdr false
  let (_,ptrs) ← lookup o "pointers"
  let (_,choose) ← lookup o "choose"
  let syms := o.raw.map (fun s => (s.info%16,s.shndx))
  let base := ptrs.value
  let inputs ← ["choose","external","second","external2","pointers"].indexed.mapM fun (i,n) => do
    let (sym,_) ← lookup o n
    return (Lane.symbolic,Record.mk (base+8*(i+1)) (sym*2^32+1) 0)
  let localWord := (Lane.relative,Record.mk (base+48) 8 (Int.ofNat (base+56)))
  let hiddenResolver := Record.mk (if lld then base+64 else base) 37 (Int.ofNat (choose.value+1))
  let first := if lld then
      (Lane.relative,Record.mk base 8 (Int.ofNat ((choose.value+3+15)/16*16)))
    else (Lane.irelative,hiddenResolver)
  let p : Pool := { files := [[first] ++ inputs ++ [localWord]],
                    ifuncs := if lld then [hiddenResolver] else [] }
  let m : Mode := ⟨lld,true,true,.pool⟩
  let expected := data .X86_64 (reorder .X86_64 m syms p.records)
  need (tab.relCount == p.relatives.length && tab.size == expected.length &&
    Store.read (bytes b) tab.base tab.size == expected) "IFUNC order"
  need (expected != data .X86_64 (reorder .X86_64 {m with hasIfunc := false, lld := false}
    syms p.records)) "policy control accepted"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  IO.ofExcept (rust (← IO.FS.readBinFile (dir ++ "/rust")))
  let mut n := 0
  for a in all do
    let name := ((reprStr a).splitOn ".").getLast!
    for mode in ["gnu","lld","nocomb"] do
      if a == .Ppc64V1 && mode != "gnu" then continue
      let b ← IO.FS.readBinFile s!"{dir}/{name}-{mode}.so"
      if let .error e := linked a ⟨mode != "gnu",mode != "nocomb",false,.pool⟩ b then
        throw (IO.userError s!"{name}-{mode} {e}")
      n := n+1
  for mode in ["ld.bfd","ld.lld"] do
    IO.ofExcept (choices (← IO.FS.readBinFile s!"{dir}/{mode}-choices.so") (mode == "ld.lld"))
  IO.println s!"Order: 4620 Rust rows, 105 reservation checks, {n} ABI links, {4*n} rejected swaps, 2 IFUNC links"
