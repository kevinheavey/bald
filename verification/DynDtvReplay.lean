import IndexedList
import LinkReferenceDynamicDtv

open Relr Relr.Dynamic Dtv Mapping Elf

private def parseLine (s : String) : IO (List Nat) := do
  let some ns := (s.splitOn " ").mapM String.toNat? | throw (IO.userError "invalid DTV trace")
  return ns

private def bytesOf (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def provider (b : ByteArray) (gen : Nat) :
    Except String (NameBytes × Image × List DynSym) := do
  let d ← readDir b
  let [(i,s)] := d.ss.indexed.filter (fun x => x.2.kind == 7) | throw "expected one PT_TLS"
  let align := number b (number b 32 8 + i*56 + 48) 8
  need (align == 16 && s.vaddr % align == 0 && s.offset % align == 0 &&
    s.filesz == 16 && s.memsz == 8216 && d.needed.isEmpty &&
    mapRange d.ss b.size s.vaddr s.filesz == some s.offset) "invalid dynamic PT_TLS"
  let defs := (← Tls.symbols b d).drop 1
  need (defs.length == 2 && defs.all fun sym =>
    sym.info == 0x16 && sym.visibility == 0 && sym.shndx > 0 && sym.shndx < 0xff00 &&
    sym.value+8 ≤ s.memsz) "invalid dynamic TLS provider"
  return (d.soname,⟨gen,align,Tls.template b s⟩,defs)

private def consumer (b lib : ByteArray) (src : Option ByteArray) (name : NameBytes)
    (image : Image) (defs : List DynSym) :
    Except String (List Group) := do
  let d ← readDir b
  let deps := if src.isSome then [name,LinkReference.Dynamic.TlsUse.loader] else [name]
  need (d.needed == deps && d.ts.lookup 30 == some 8 && d.ts.lookup 0x6ffffffb == some 1)
    "expected a GD and TLSDESC consumer"
  let syms ← Tls.symbols b d
  let some t ← table b d.ss d.ts 7 8 9 24 | throw "missing dynamic TLS RELAs"
  need (t.size == 144) "incomplete dynamic TLS group"
  let some j := d.ts.lookup 23 | throw "missing PLT"
  let some q := mapRange d.ss b.size j 24 | throw "unmapped PLT"
  let idx := number b (q+12) 4
  let some fn := syms[idx]? | throw "bad GD function"
  need (d.ts.lookup 20 == some 7 && d.ts.lookup 2 == some 24 &&
    fn.name == bytesOf "__tls_get_addr" && fn.shndx == 0 &&
    Tls.row b q (number b q 8) idx 7 0) "expected GD PLT"
  let some a := decode b syms defs t.offset | throw "bad initialized TLS relocations"
  let some z := decode b syms defs (t.offset+72) | throw "bad zero TLS relocations"
  need (a.site+32 == z.site && a.sym.name == bytesOf "baldtls_init" &&
    z.sym.name == bytesOf "baldtls_zero" && a.off == 8 && z.off == 16 &&
    d.ss.indexed.any fun (i,s) => Mapping.hit a.site s && z.site+32 ≤ s.vaddr+s.filesz &&
      (number b (number b 32 8 + i*56+4) 4).testBit 1) "bad TLS slots"
  if let some obj := src then
    -- The reference deliberately versions __tls_get_addr against the
    -- interpreter. Audit the exact input and both physical slot pairs.
    let f ← Relr.Elf.Objects.readInfoAs 8 1 obj
    let x ← LinkReference.Dynamic.TlsUse.prepare d.soname obj f [lib] true
    let c ← LinkReference.Dynamic.TlsUse.audit x b
    let [m] := x.modules | throw "expected one TLS provider"
    need (m.file == lib && m.name == name && m.defs == defs && c.obj.raw == syms &&
      m.defs.all (·.value < m.segment.memsz)) "mismatched DTV symbol tables"
    need (m.segment.filesz ≤ m.segment.memsz && m.align == image.align &&
      Tls.template m.file m.segment == image.data) "mismatched DTV template"
    need (decide (LinkReference.Dynamic.TlsUse.Paired x a ∧ LinkReference.Dynamic.TlsUse.Paired x z))
      "unpaired DTV instructions"
  return [a,z]

private def checkWords (groups : List Group) (id gen bias : Nat) (slots : List (List Nat)) :
    Except String (Store.File × List RuntimePlan) := do
  let [_,_,_,resolver,_,_,_,_] :: _ :: [] := slots | throw "missing dynamic descriptor"
  need (0 < id && id < 2^64 && 0 < resolver && resolver < 2^64 && 0 < gen && gen < 2^64)
    "invalid ID, generation or resolver"
  let mut plans : Array RuntimePlan := #[]
  for g in groups, slot in slots do
    let some p := slot[4]? | throw "bad descriptor"
    need (0 < p && p+24 ≤ 2^64 && p%8 == 0 && bias+g.site+32 ≤ 2^64)
      "invalid dynamic TLS pointer"
    plans := plans.push (RuntimePlan.lower g bias id resolver p gen)
  let cs := plans.toList.flatMap RuntimePlan.cells
  need (Runtime.valid cs) "overlapping dynamic TLS cells"
  let mem := Runtime.loaded (fun _ => 0) cs []
  let get := RuntimePlan.fetch mem
  for plan in plans, slot in slots do
    let s := plan.site
    let a := get (s+24)
    need (slot == [s-bias,get s,get (s+8),get (s+16),a,get a,get (a+8),get (a+16)])
      "wrong dynamic TLS words"
  return (mem,plans.toList)

private def demand (mem : Store.File) (plans : List RuntimePlan) (w : World)
    (tp base t : Nat) : Except String (World × List Nat) := do
  let mut cur := w
  let mut out := #[]
  for viaDesc in [t%2 == 0,t%2 != 0] do
    for p in plans do
      let candidate := if out.isEmpty then base else 0
      let some next := p.service mem cur ⟨tp,candidate,viaDesc⟩ | throw "dynamic TLS access failed"
      let some x := fast next tp p.modid p.generation | throw "lost allocation"
      out := out.push (if viaDesc then desc x tp p.offset else gd x p.offset)
      cur := next
  return (cur,out.toList)

private def runRound (src : Option ByteArray) (w : World) (i id : Nat) (prior : List Nat) (lib root : ByteArray)
    (lines : List (List Nat)) : Except String (World × List Nat) := do
  let [modid,bias] :: a :: b :: rows := lines | throw "bad round"
  let some gen := a[7]? | throw "no generation"
  let (name,m,defs) ← provider lib gen
  let gs ← consumer root lib src name m defs
  need (modid == id && rows.length == 4) "expected module ID reuse and four threads"
  let (mem,plans) ← checkWords gs id gen bias [a,b]
  let some loaded := load w id m | throw "non-monotone generation"
  need ((load loaded id {m with generation := gen+1}).isNone) "double load accepted"
  let mut cur := loaded
  let mut tps : List Nat := []
  let mut bases : List Nat := []
  for (t,row) in rows.indexed do
    let tp :: before :: base :: rest := row | throw "missing thread"
    need (0 < tp && tp < 2^64 && before == 0 && rest.length == 56 && !tps.contains tp &&
      (i == 0 || prior.contains tp) && bases.all fun y =>
        y+m.data.length ≤ base || base+m.data.length ≤ y) "overlap or wrong thread history"
    tps := tp :: tps
    bases := base :: bases
    need ((visible cur tp id).isNone && (fast cur tp id gen).isNone &&
      (access cur tp id w.epoch 8 base).isNone &&
      (access cur tp id gen 8 (2^64-16)).isNone &&
      (access cur tp id gen 8 (base+1)).isNone && (access cur tp id gen m.data.length base).isNone)
      "accepted stale, misaligned or out-of-bounds access"
    let (first,observed) ← demand mem plans cur tp base t
    let some x := visible first tp id | throw "allocation not published"
    need (first.seen tp == gen && x.base == base && x.generation == gen &&
      observed == rest.take 4 && x.data.take 24 == (rest.drop 4).take 24)
      "first access address or template mismatch"
    let changed := x.data.take 8 ++ octets 8 (100*i+t+1) ++ octets 8 (1000*i+t+20) ++ x.data.drop 24
    let some updated := Dtv.replace first tp id changed | throw "thread write failed"
    cur := updated
  for (t,row) in rows.indexed do
    let tp :: _ :: base :: rest := row | throw "missing thread"
    -- A hit must not depend on a second allocation. Pass an invalid base.
    let (cached,observed) ← demand mem plans cur tp 0 t
    let some x := fast cached tp id gen | throw "lost allocation"
    need (x.base == base && observed == (rest.drop 28).take 4 &&
      x.data.take 24 == rest.drop 32) "cross-thread interference or wrong cached address"
    cur := cached
  let closed := unload cur id
  for tp in tps do
    need ((visible closed tp id).isNone && (access closed tp id gen 8 0).isNone &&
      ((refresh closed tp).slot tp id).isNone) "old slot still available after unload"
  -- Retain the unsynchronized slots, so the next round exercises lazy reclamation.
  return (closed,tps)

def main (args : List String) : IO Unit := do
  let (dir,reference) ← match args with
    | [dir] => pure (dir,false)
    | ["--reference",dir] => pure (dir,true)
    | _ => throw (IO.userError "expected [--reference] dynamic TLS directory")
  let readFile := fun (name : String) => IO.FS.readBinFile (dir ++ "/" ++ name)
  let lines ← (← IO.FS.lines (dir ++ "/trace")).toList.mapM parseLine
  let [id,_] :: _ := lines | throw (IO.userError "missing module ID")
  unless lines.length == 21 do throw (IO.userError "incomplete dynamic TLS evidence")
  let mut w := Dtv.empty
  let mut prior := []
  for i in [:3] do
    let lib ← readFile s!"dtv{i}.so"
    let root ← readFile s!"root{i}.so"
    let src ← if reference then some <$> readFile s!"root{i}.so.o" else pure none
    let replay := runRound src w i id prior lib
    let batch := (lines.drop (7*i)).take 7
    let (next,tps) ← IO.ofExcept (replay root batch)
    let some a := batch[1]? | throw (IO.userError "missing slot")
    for index in [0,1,2,3,4,5,6,7] do
      if let .ok _ := replay root (batch.set 1 (a.set index 0)) then
        throw (IO.userError s!"accepted zeroed slot word {index}")
    let some b := batch[2]? | throw (IO.userError "missing argument")
    let some arg := a[4]? | throw (IO.userError "missing pointer")
    if let .ok _ := replay root (batch.set 2 (b.set 4 arg)) then
      throw (IO.userError "accepted overlapping descriptor arguments")
    if i > 0 then
      let old := w.epoch-1
      let stale := (batch.set 1 (a.set 7 old)).set 2 (b.set 7 old)
      if let .ok _ := replay root stale then
        throw (IO.userError "accepted old generation after unload")
    let some row := batch[3]? | throw (IO.userError "missing thread")
    for index in [1,2,3,7,31,35] do
      if let .ok _ := replay root (batch.set 3 (row.set index 255)) then
        throw (IO.userError s!"accepted corrupt thread observation {index}")
    if i == 0 then
      let more := if reference then ["gd-code","desc-code","version"] else []
      for name in ["module","offset","desc","site"] ++ more do
        if let .ok _ := replay (← readFile name) batch then
          throw (IO.userError s!"accepted {name} mutation")
    w := next
    prior := tps
  for tp in prior do
    w := exitThread w tp
    unless (w.slot tp id).isNone do throw (IO.userError "thread exit retained a slot")
  let label := if reference then "Lean-linked " else ""
  IO.println s!"Verified {label}GD and dynamic TLSDESC across three module lifetimes and four persistent threads"
