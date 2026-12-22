import IndexedList
import LinkReferenceDynamicTlsRuntimeProofs

open Relr Relr.Dynamic Tls Store

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def parseLine (s : String) : IO (List Nat) := do
  let some ns := (s.splitOn " ").mapM String.toNat? | throw (IO.userError "invalid TLS trace")
  return ns

private def check (resolver : Nat) (ms : List Module) (gs : List Group)
    (slots rows : List (List Nat)) : IO (List Block) := do
  ensure (resolver != 0 && gs.length == 4 && rows.length == 8) "missing TLS evidence"
  for g in gs, slot in slots, name in ["init","zero","other","more"] do
    ensure (g.sym.name == ("baldtls_" ++ name).toUTF8.data.toList.map UInt8.toNat &&
      slot == g.site :: words resolver g) "loaded TLS words"
  let mut blocks : Array Block := #[]
  let mut writes : Array Change := #[]
  for (i,row) in rows.indexed do
    let tp :: base :: rest := row | throw (IO.userError "missing thread addresses")
    let some m := ms[i%2]? | throw (IO.userError "missing provider")
    ensure (m.segment.memsz == 24 && rest.length == 54) "unexpected TLS size"
    let x := m.block tp
    ensure (base == x.base && base % m.align == 0) "static TLS placement"
    if i%2 == 1 then ensure (blocks.back?.map Block.tp == some tp) "inconsistent TP"
    blocks := blocks.push x
    writes := writes.push ⟨x,8,octets 8 (100*x.id+i/2)⟩
    writes := writes.push ⟨x,16,octets 8 (1000*x.id+i/2)⟩
  let bs := blocks.toList
  ensure (layout bs) "overlapping TLS blocks"
  ensure (writes.all fun c => bs.contains c.owner && c.offset+c.data.length ≤ c.owner.init.length)
    "invalid mutation range"
  let initial := initialMemory (fun _ => 255) bs
  let final := queue initial (writes.toList.map Change.write)
  for x in bs, row in rows do
    ensure (read initial x.base 24 == (row.drop 2).take 24 &&
      read final x.base 24 == row.drop 32) "thread bytes"
    let refs := gs.filter fun g => g.sym.id == x.id
    ensure (refs.length == 2) "missing TLS model"
    for (i,g) in refs.indexed do
      let [a,b,c,d,e] := words resolver g | throw (IO.userError "wrong TLS word count")
      let [gdAddr,ieAddr,descAddr] := (row.drop (26+i*3)).take 3 | throw (IO.userError "missing access")
      ensure (b + 8 ≤ x.init.length && gd bs x.tp a b == some gdAddr &&
        ie x.tp c == ieAddr && runDesc resolver x.tp (d,e) == some descAddr &&
        gdAddr == x.base + 8*(i+1)) "thread address"

  return bs

open LinkReference.Dynamic

private def linked (x : TlsUse.Image) (root : ByteArray)
    (resolver : Nat) (header : List Nat) (slots rows : List (List Nat)) : IO Unit := do
  let [bias,plt,helper] := header | throw (IO.userError "missing resolver trace")
  let c ← IO.ofExcept (TlsUse.audit x root)
  let cfg : Runtime.Config := ⟨.now,false,fun _ _ => 0,0,fun _ => none,resolver⟩
  let other := fun _ : Runtime.Record => Runtime.Action.data (Runtime.word helper)
  let t ← IO.ofExcept (TlsUse.Runtime.trace c cfg other)
  let nonTls := (TlsUse.requests x).filter (fun r => ![16,17,18,36].contains r.kind)
  ensure (nonTls.length == 1 && nonTls.all (fun r => r.plt && r.kind == 7 && r.offset == plt) &&
    0 < helper && Elf.peek 8 (t.mem []) plt == helper) "wrong resolver slot"
  let some table ← IO.ofExcept (Elf.table root c.obj.dir.ss c.obj.dir.ts 7 8 9 24)
    | throw (IO.userError "missing TLS records")
  let some gs := (List.range 4).mapM fun i => decode root c.obj.raw x.modules (table.offset+96*i)
    | throw (IO.userError "wrong relocation groups")
  let bs ← check resolver x.modules gs slots rows
  ensure (x.sites.length == 12 && table.size == 384) "incomplete access models"
  for g in gs, slot in slots do
    let loaded := (List.range 5).map fun i => Elf.peek 8 (t.mem []) (g.site+8*i)
    ensure (slot == g.site :: loaded) "TLS cells differ from glibc"
    let inputs := x.sites.filter (·.slot.name == g.sym.name)
    for (col,model) in [TlsUse.Model.gd,.ie,.desc].indexed do
      let [u] := inputs.filter (·.slot.model == model) | throw (IO.userError "missing access")
      for w in bs, row in rows do
        if w.id != g.sym.id then continue
        let a := TlsUse.Runtime.execute u (t.mem [])
          x.layout.spots bias bs w.tp resolver
        let column := 26 + (if g.sym.value == 8 then 0 else 3) + col
        ensure (a.isSome && a == row[column]?) "installed code and TLS words disagree"

def main (args : List String) : IO Unit := do
  let (reference,dir) ← match args with
    | [dir] => pure (false,dir)
    | ["--reference",dir] => pure (true,dir)
    | _ => throw (IO.userError "expected TLS directory")
  let readFile := fun (name : String) => IO.FS.readBinFile (dir ++ "/" ++ name)
  let lines ← (← IO.FS.lines (dir ++ "/trace")).toList.mapM parseLine
  let (header,lines) := if reference then (lines.headD [],lines.drop 1) else ([],lines)
  let [i,p] :: a :: b :: [j,q] :: c :: d :: rows := lines | throw (IO.userError "invalid layout")
  let some resolver := a[4]? | throw (IO.userError "missing resolver")
  let left ← IO.ofExcept (provider (← readFile "bald_tls_0.so") i p)
  let right ← IO.ofExcept (provider (← readFile "bald_tls_1.so") j q)
  let ms := [left,right]
  let root ← readFile "root.so"
  let bad := ["module","symbol","offset","desc","site"]
  if reference then
    let input ← readFile "root.so.o"
    let prepared ← IO.ofExcept (TlsUse.prepare (ascii "root.so")
      [input] (ms.map Module.file) true)
    let x := {prepared with modules := ms}
    linked x root resolver header [a,b,c,d] rows
    for name in bad do
      if let .ok _ := TlsUse.audit x (← readFile name) then
        throw (IO.userError s!"accepted {name}")
    if let .ok _ := TlsUse.audit {x with modules := ms.reverse} root then
      throw (IO.userError "wrong TLS scope")
    let same := {x with modules := [left,{right with id := i}]}
    let cert ← IO.ofExcept (TlsUse.audit same root)
    let cfg : Runtime.Config := ⟨.now,false,fun _ _ => 0,0,fun _ => none,resolver⟩
    if let .ok _ := TlsUse.Runtime.trace cert cfg (fun _ => .data (Runtime.word 0)) then
      throw (IO.userError "duplicate TLS IDs")
  else
    let gs ← IO.ofExcept (groups root ms)
    let _ ← check resolver ms gs.gs [a,b,c,d] rows
    for name in bad do
      if let .ok _ := groups (← readFile name) ms then throw (IO.userError s!"accepted {name}")
    if let .ok _ := groups root [left,{right with id := i}] then throw (IO.userError "duplicate TLS IDs")
    if let .ok _ := groups root ms.reverse then throw (IO.userError "wrong TLS scope")
  if let .ok _ := provider (← readFile "bad-size") i p then throw (IO.userError "accepted bad PT_TLS")
  let source := if reference then "Lean" else "Bald"
  IO.println s!"Verified {source} TLS with 20 words and 48 live addresses across eight thread blocks"
