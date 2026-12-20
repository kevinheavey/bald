import IndexedList
import DynFlowFile

open Relr Relr.Dynamic Flow

private def numbers (s : String) : IO (List Nat) := do
  let some ns := (s.splitOn " ").mapM String.toNat? | throw (IO.userError "invalid flow trace")
  return ns

private def makeEntry (obj : Mixed.Image) (got : Nat) (row : List Nat) : IO Flow.Entry := do
  let [slot,sym,desc,pc,i] := row | throw (IO.userError "missing GOT input")
  let name := s!"object_{i}".toUTF8.data.toList.map UInt8.toNat
  let some e := reference obj got pc name | throw (IO.userError "not an imported TLS reference")
  if e.slot != slot || e.sym != sym || e.kind != (if desc == 1 then Kind.desc else Kind.tp) then
    throw (IO.userError "ELF instruction and independent section inputs disagree")
  if (reference obj got pc [] |>.isSome) || (reference obj got (pc+1) name |>.isSome) then
    throw (IO.userError "accepted empty name or displaced reference")
  return e

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def replay (path : String) : IO Unit := do
  let lines ← (← IO.FS.lines (path ++ "/trace")).toList.mapM numbers
  let [got,start,first,shared,fast] :: rows := lines | throw (IO.userError "missing layout")
  let raw ← IO.FS.readBinFile (path ++ "/root.so")
  let provider ← IO.FS.readBinFile (path ++ "/data.so")
  let size := raw.size
  let n := rows.length*24
  let src : Source := ⟨ByteArray.mk (Array.replicate size 0),0,if shared == 1 then none else some [1]⟩
  let cfg : Cfg := ⟨got,0,false,true,shared == 1,false,false⟩
  -- Neither surrounding region contains any TLS relocation bytes.
  let before := [Store.Write.mk 0 (Store.read (Elf.bytes raw) 0 start),
    ⟨start,List.replicate n 165⟩]
  let after := [Store.Write.mk (start+n) (Store.read (Elf.bytes raw) (start+n) (size-(start+n)))]
  let some skeleton := Relr.ByteStore.batch src.bytes (before ++ after)
    | throw (IO.userError "invalid surrounding file")
  let template ← IO.ofExcept (Mixed.image {src with bytes := skeleton})
  let entries ← rows.mapM (makeEntry template got)
  let j : Job := ⟨src,before,after,cfg,false,8,start,first,entries⟩
  ensure (j.rows.length == entries.length) "incomplete plan"
  let route := CfgMir.route cfg false 8 start size entries
  ensure (route == (if fast == 1 then .fast else .ordinary)) "wrong optimization"
  let data : Source := ⟨provider,0x7000000,none⟩
  let config : Runtime.Config := ⟨.now,false,fun _ _ => 0,0x1000000,fun _ => some (1,4096),888⟩
  let checked ← IO.ofExcept (certifyFile j raw config [data])
  let obj := checked.root
  let group := checked.group
  if shared == 1 then
    let flags := (obj.dir.ts.lookup 30).getD 0
    ensure (flags == 16 || flags == 24) "expected DF_STATIC_TLS"
    ensure (!validTags 62 true obj.dir.ts) "unexpected static TLS in ordinary reader"
    ensure (!validTags 183 true obj.dir.ts (staticTls := true)) "static TLS accepted on a different ABI"
    ensure ((certifyFile j raw {config with tls := fun _ => none} [data]).toOption.isNone)
      "accepted missing TLS placement"
    let dyn := obj.dir.dyn
    let some i := (List.range (dyn.filesz/16)).find? fun i => Elf.number raw (dyn.offset+16*i) 8 == 30
      | throw (IO.userError "missing dynamic flags")
    let edited := raw.set! (dyn.offset+16*i+8) (UInt8.ofNat (flags+32))
    let bad ← IO.ofExcept (Mixed.image {obj.src with bytes := edited})
    ensure ((Runtime.check config bad checked.files).toOption.isNone) "accepted unknown flags"
  ensure (group.batches.flatten.length == first + entries.length) "missing runtime rows"
  for (i,e) in entries.indexed do
    let some c := group.batches.flatten[first+i]? | throw (IO.userError "missing runtime cell")
    ensure (c.site == got + e.slot) "wrong runtime site"
    let arg := 2^64 + 8*i - 4096
    let expected := (if e.kind == .desc then Runtime.word 888 else []) ++ Runtime.word arg
    let .data actual := c.action | throw (IO.userError "unexpected TLS action")
    ensure (actual == expected) "wrong runtime action"
  let corrupt := fun off => raw.set! off (raw.get! off ^^^ 1)
  for off in [start,start+8,start+12,start+n-1] do
    ensure ((certifyFile j (corrupt off) config [data]).toOption.isNone) "accepted edited relocation"
  for w in [Store.Write.mk (start-1) [0,1], ⟨start+n-1,[1]⟩, ⟨size,[0]⟩, ⟨0,[256]⟩] do
    ensure ((link {j with after := w :: after}).toOption.isNone) "accepted interfering write"
  ensure ((link {j with first := first+1}).toOption.isNone) "wrong table position accepted"

def main (args : List String) : IO Unit := do
  for path in args do replay path
