import IndexedList
import DynGlibcLookup

open Relr Relr.Dynamic Relr.Dynamic.Glibc Relr.Dynamic.Runtime Relr.Dynamic.Mixed
open Relr.Elf

private def reference : Except String ByteArray := do
  let mut code := ByteArray.mk (Array.replicate start 0)
  let mut count := 0
  for pc in [start:stop] do
    let some i := listing pc | continue
    need (pc == code.size && !i.code.isEmpty) "instruction gap or overlap"
    count := count+1
    for byte in i.code do
      need (byte < 256) "unencodable byte"
      code := code.push (UInt8.ofNat byte)
  need (count == 167 && code.size == stop) "wrong glibc listing extent"
  let mut n := 0
  for pc in [0xa2cf:0xb1cb] do
    let some i := Lookup.listing pc | continue
    for (j,byte) in i.code.indexed do
      need (byte < 256) "unencodable lookup byte"
      code := code.set! (pc+j) (UInt8.ofNat byte)
    n := n+1
  need (n == 68) "wrong lookup listing extent"
  return code

private def lookupBoundary (h : Hooks) : Nat → Glibc.State → Option Glibc.State
  | 0, _ => none
  | fuel+1, s =>
    if s.pc == 0x111cf then some s else do
      let i ← listing s.pc
      lookupBoundary h fuel (i.next h s)

private def numberList (s : String) : IO (List Nat) := do
  let some ns := (s.splitOn " ").mapM String.toNat? | throw (IO.userError "bad trace")
  return ns

private def field (o : Image) (key : Nat) : Except String Nat := do
  let some v := o.dir.ts.lookup key | throw "missing dynamic field"
  return o.src.bias+v

private def tagAddr (o : Image) (key : Nat) : Except String Nat := do
  let some (idx,_) := o.dir.ts.indexed.find? (fun x => x.2.1 == key) | throw "missing tag"
  return o.src.bias+o.dir.dyn.vaddr+16*idx

private def install (m : Store.File) (xs : List (Nat × Nat)) : Store.File :=
  xs.foldl (fun mem (p,v) => wordWrite mem p 8 v) m

private def versionHash (o : Image) (i : Nat) : Except String Nat := do
  let some s := atIndex o i | throw "invalid version ordinal"
  let some name := s.sym.versionName | throw "unversioned request"
  return VersionTable.hash name

private def stack := 0x500000000008
private def tls := 0x400000000000
private def retPC := 0x600000000000

private def startRegs (root ordinal : Nat) : Reg → Nat := fun r =>
  if r == di then root else if r == si then ordinal else if r == sp then stack else r+100

private def stepN (h : Glibc.Hooks) : Nat → Glibc.State → Except String Glibc.State
  | 0, s => return s
  | n+1, s => do
    let some i := Lookup.listing s.pc | throw "lookup fragment left its listing"
    stepN h n (i.next h s)

/-- Run the actual GNU probe blocks. Intervening register assignments
identify the provider and move to each row of the decoded bucket. -/
private def probe (h : Glibc.Hooks) (s : Glibc.State) (t : HashIndex.Table)
    (owner bits chainBase : Nat) (name : NameBytes) (k : Nat) : Except String Unit := do
  let regs := (((s.put 12 (s.reg 15)).put bx owner).put dx bits).put di t.heads.size
  let ready ← stepN h 15 {regs with pc := 0xa2cf}
  need (t.bloomOK name && ready.pc == 0xa540) "provider bloom rejected the winner"
  let head ← stepN h 7 ready
  let some path := t.path (t.bucket name) | throw "unterminated chain"
  need (head.pc == 0xa559 && path.head? == some (head.reg ax) && path.contains k)
    "provider bucket missed the selected definition"
  let mut loc := chainBase+head.reg ax*4
  for i in path do
    let row ← stepN h 5 {head.put 13 loc with pc := 0xa5ad}
    let matchPC := if t.fingerprint name i then 0xa5ba else 0xa5a0
    need (loc == chainBase+i*4 && row.pc == matchPC && (i != k || row.pc == 0xa5ba))
      "GNU hash fingerprint mismatch"
    let advance ← stepN h 3 {row with pc := 0xa5a0}
    let nextPC := if path.getLast? == some i then 0xad16 else 0xa5ad
    need (advance.reg 13 == loc+4 && advance.pc == nextPC) "wrong GNU chain terminator"
    loc := advance.reg 13

private def fixture (client provider : ByteArray) (trace : List (List Nat))
    (mt cache indirect : Nat) (privateABI waiter : Bool) : Except String Unit := do
  let [a,b,root,owner,slot,init0,init1]::rest := trace | throw "trace header"
  let c ← image ⟨client,a,none⟩
  let d ← image ⟨provider,b,none⟩
  let policy := if cache == 1 then Policy.lazy else Policy.noCache
  let answers : Ifunc.Returns := fun _ target => target+8
  let cfg : Config := ⟨policy,false,answers,tls,fun _ => none,0⟩
  let g ← Runtime.check cfg c [d]
  let rows ← records c
  let (_,tables) ← HashIndex.decode d.src.bytes d.dir.ss d.dir.ts
  let some tbl := tables.getLast? | throw "missing provider table"
  let .gnu bloom shift := tbl.format | throw "expected GNU provider"
  let bits := (← field d 0x6ffffef5)+16
  let buckets := bits+8*bloom.size
  let chainBase := buckets+4*tbl.heads.size-4*tbl.first
  let (versions,scope,flags,calls) ← if privateABI then do
    let [sa,sy,j,v,ver,result,sc,f]::[str]::[symbols]::[plt]::[versym]::[h1]::[h2]::gnu::calls := rest
      | throw "bad link map"
    need (gnu == [tbl.heads.size,bloom.size-1,shift,bits,buckets,chainBase]) "wrong private GNU hash fields"
    need (sa == (← tagAddr c 5) && sy == (← tagAddr c 6) &&
      j == (← tagAddr c 23) && v == (← tagAddr c 0x6ffffff0) &&
      result == 0 && ver > 0 && sc > 0 && (f &&& 32) == 0 &&
      str == (← field c 5) && symbols == (← field c 6) && plt == (← field c 23) &&
      versym == (← field c 0x6ffffff0) && h1 == (← versionHash c 1) &&
      h2 == (← versionHash c 2)) "private loader metadata mismatch"
    pure (ver,sc,f,calls)
  else pure (0x610000000000,0x620000000000,0,rest)
  let initial := g.mem []
  need (rows.length == 2 && calls.length == 4 && init0 == peek 8 initial slot &&
    init1 == peek 8 initial (slot+8)) "wrong initial slots"
  let mut mem := install initial [(root,a),(owner,b),(root+0x320,versions),(root+0x378,0),
    (root+0x3c8,scope),(versions+56,← versionHash c 1),(versions+80,← versionHash c 2),
    (stack,retPC),(0x35af0,1-cache)]
  mem := wordWrite mem (root+0x356) 1 flags
  for (off,key) in [(0x68,5),(0x70,6),(0xf8,23),(0x208,0x6ffffff0)] do
    let p ← tagAddr c key
    mem := install mem [(root+off,p),(p+8,← field c key)]
  mem := wordWrite (wordWrite mem (owner+0x330) 4 (bloom.size-1)) (owner+0x334) 4 shift
  mem := install mem [(owner+0x338,bits),(owner+0x340,buckets),(owner+0x348,chainBase)]
  let mut history := []
  for call in calls do
    let [i,before,observed,got0,got1,after] := call | throw "call shape"
    let some r := rows[i]? | throw "bad ordinal"
    let site := a+r.offset
    let some ref := atIndex c r.index | throw "request index"
    let some win ← choose false (entries g.os) ref.sym | throw "missing definition"
    let [k] := (List.range d.raw.length).filter (fun k =>
      ((atIndex d k).map Entry.sym) == some win.sym) | throw "ambiguous definition"
    let sym := (← field d 6)+24*k
    let refp := (← field c 6)+24*r.index
    let ver := versions+24*((peek 2 mem ((← field c 0x6ffffff0)+2*r.index))%32768)
    let arg : Args := ⟨(← field c 5)+peek 4 mem refp,root,refp,scope,ver,1,
      if mt == 1 then 5 else 1,0⟩
    let target := win.sym.addr
    let addr := (route r win).value answers site
    need (r.plt && r.kind == 7 && r.index == i+1 && site == slot+8*i &&
      before == mt && after == mt && peek 4 mem (ver+8) == (← versionHash c r.index) &&
      (win.raw.info%16 == 10) == (indirect == 1) &&
      (indirect == 0 || peek 8 mem target == 0xc300000001058d48) &&
      mem addr == 0xb8 && mem (addr+5) == 0xc3 && peek 4 mem (addr+1) == observed)
      "expected versioned function, resolver and native result"
    if cache == 0 || (first site history).isNone then
      let h : Glibc.Hooks := ⟨fun x => if x == arg then ⟨owner,sym,waiter⟩ else ⟨0,0,false⟩,
        fun t => t+8,fun _ t => t⟩
      let init : Glibc.State := {
        reg := startRegs root i,mem,pc := start,zf := false,
        tp := tls,multi := mt,flag := 0}
      let some boundary := lookupBoundary h 167 init | throw "missing direct lookup call"
      need (arguments boundary == arg && Store.read boundary.mem arg.name (ref.sym.name.length+1)
        == ref.sym.name ++ [0]) "bad lookup arguments or name"
      let some hashed := Lookup.run h (32+14*ref.sym.name.length) (Lookup.call boundary)
        | throw "lookup did not finish hashing"
      need (hashed.reg 15 == HashIndex.gnuHash ref.sym.name && hashed.pc == 0xaef8)
        "unrolled name hash mismatch"
      probe h hashed tbl owner bits chainBase ref.sym.name k
      let some endState := Glibc.run h 167 init | throw "machine did not return"
      let sync : List Glibc.Event := if mt == 0 then [.lookup arg] else
        [.enter,.lookup arg,.exchange (if waiter then 2 else 1)] ++
          (if waiter then [.system 202 (tls+28) 129 1 0] else [])
      let log := sync ++ (if indirect == 1 then [.invoke target] else []) ++
        (if cache == 1 then [.write site 8 addr] else [])
      need (endState.events.reverse == log && endState.reg ax == addr &&
        endState.done && endState.pc == retPC && endState.reg sp == stack+8 &&
        endState.flag == 0 && [bx,bp,12,13,14,15].all (fun n => endState.reg n == init.reg n))
        s!"wrong machine effects {repr endState.events.reverse}, expected {repr log}"
      mem := endState.mem
    history := history ++ [⟨site,answers⟩]
    let predicted := g.mem history
    for (p,actual) in [(slot,got0),(slot+8,got1)] do
      need (actual == peek 8 mem p && actual == peek 8 predicted p) "GOT mismatch"

def main (args : List String) : IO Unit := do
  let [dir,loader] := args | throw (IO.userError "expected fixtures and loader")
  let ref ← IO.ofExcept reference
  let pinned := loader != "listing"
  let ld ← if pinned then IO.FS.readBinFile loader else pure ref
  if !Glibc.check ld then throw (IO.userError "_dl_fixup machine code mismatch")
  if !Lookup.check ld then throw (IO.userError "_dl_lookup_symbol_x code mismatch")
  for p in [0xa2cf,0xa2f8,0xa545,0xa5a7,0xa5b9,0xae90,0xaeb8,0xaec8,0xaedc,0xaeee,0xaef6,0xb159,0xb1ca] do
    if Lookup.check (ld.set! p (ld.get! p ^^^ 1)) then throw (IO.userError "bad hash opcode accepted")
  for p in [0x110d0,0x1111d,0x11174,0x111a0,0x111cf,0x1121f,0x11257,0x11272,0x112a2,
      0x1130c,0x11358,0x1136b] do
    if Glibc.check (ld.set! p (ld.get! p ^^^ 1)) then throw (IO.userError "bad opcode accepted")
  for ind in [0,1] do
    let root := System.FilePath.mk dir / toString ind
    let client ← IO.FS.readBinFile (root / "client.so")
    let provider ← IO.FS.readBinFile (root / "provider.so")
    for multi in [0,1] do
      for cache in [0,1] do
        let lines ← IO.FS.lines (root / s!"{multi}-{cache}")
        let rows ← lines.toList.mapM numberList
        let replay := fixture client provider rows multi cache ind pinned
        IO.ofExcept (replay false)
        if multi == 1 then IO.ofExcept (replay true)
        let some last := rows.getLast? | throw (IO.userError "missing trace")
        for i in [1,2,3,4,5] do
          let forged := rows.dropLast ++ [last.set i (last[i]!+1)]
          if (fixture client provider forged multi cache ind pinned false).toOption.isSome then
            throw (IO.userError "forged observation accepted")
  let mode := if pinned then "live Debian glibc 2.41 ld.so and link maps" else "reference listing and ABI inputs"
  IO.println s!"Checked 167 _dl_fixup and 68 lookup instructions against {mode} and 32 native PLT calls"
