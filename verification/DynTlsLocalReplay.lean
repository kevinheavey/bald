import LinkReferenceDynamicTlsLocalRuntime
import LinkReferenceDynamicTlsStaticProofs

/-! Rebuild a consumer with private, imported and optionally exported
TLS. Compare both resolver entries and all TLS words with live glibc
memory before following the relocated instructions in each thread. -/
open Relr Relr.Dynamic Relr.Dynamic.Tls LinkReference.Dynamic

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def parseLine (s : String) : IO (List Nat) := do
  let some ns := (s.splitOn " ").mapM String.toNat? | throw (IO.userError "invalid TLS trace")
  return ns

private def blocks (self : List Nat) (own : Nat) (dep : Module) (early : List Module)
    (delta : Nat) (row : List Nat) : IO (List Block) := do
  let tp :: base :: ext :: uses := row | throw (IO.userError "missing TP or TLS base")
  ensure (uses.length == 9+early.length && base < tp && base % 64 == 0 && tp-base == delta &&
    ext == (dep.block tp).base && ext % dep.align == 0 &&
    uses.drop 9 == early.map (fun m => (m.block tp).base)) "unexpected TLS placement"
  return ⟨tp,own,delta,self⟩ :: dep.block tp :: early.map (·.block tp)

private def compare (x : TlsUse.Image) (mem : Store.File) (bs : List Block)
    (bias resolver : Nat) (row : List Nat) : IO Unit := do
  let tp :: base :: _ :: uses := row | throw (IO.userError "missing TLS addresses")
  let (lookups,offsets) := x.localSites.partition (·.lookup)
  let (globals,locals) := lookups.partition (·.gd)
  let m := x.layout.spots
  ensure (lookups.any (·.callKind == 4) && lookups.any (fun u => TlsUse.viaGot u.callKind))
    "missing direct or indirect module lookup"
  let names := ["private_init","private_zero","private_calls"]
  for (i,n) in names.indexed do
    let [f] := x.job.exports.filter (·.name == ascii n) | throw (IO.userError "missing accessor")
    let [off] := (globals ++ offsets).filter fun a => f.value ≤ a.field && a.field+4 ≤ f.value+f.size
      | throw (IO.userError "missing accessor displacement")
    ensure (uses[i]? == some (base+off.offset m)) "wrong private TLS address"
  let mut privateAddrs := []
  for u in globals do
    let some p := TlsLocal.executeGD u m mem bias bs tp | throw (IO.userError "private TLS lookup")
    ensure (p == base+u.offset m && Tls.initialMemory (fun _ => 255) bs p == u.initial)
      "private TLS initializer"
    privateAddrs := p :: privateAddrs
  for ld in locals do
    for off in offsets do
      let some p := TlsLocal.execute ld off m mem bias bs tp | throw (IO.userError "module lookup")
      ensure (p == base+off.offset m && Tls.initialMemory (fun _ => 255) bs p == off.initial)
        "private TLS initializer"
      privateAddrs := p :: privateAddrs
  ensure (privateAddrs.eraseDups.length == 3 && (uses.take 3).all privateAddrs.contains &&
    (uses.take 3).eraseDups.length == 3) "private TLS address"
  if !x.staticSites.isEmpty then
    let mut origin := none
    for u in x.staticSites.filter (·.key.target.isNone) do
      origin := u.execute mem (addr m ".text"+u.field) bias bs tp resolver
      ensure (origin == some base) "wrong module-base descriptor"
    let mut seen := []
    for u in x.staticSites.filter (·.key.target.isSome) do
      let some p := u.execute mem (addr m ".text"+u.field) bias bs tp resolver origin
        | throw (IO.userError "private static access")
      ensure (p == base+u.offset m && (uses.take 2).contains p &&
        Tls.initialMemory (fun _ => 255) bs p == u.initial) "private static address or initializer"
      seen := (u.key.form,p) :: seen
    ensure (origin.isSome && seen.eraseDups.length ≥ 4 &&
      (uses.take 2).all fun p => seen.contains (.ie,p) &&
        (seen.contains (.desc,p) || seen.contains (.dtp,p))) "missing private access model"
  let mut seen := []
  for u in x.sites do
    let i := match u.slot.model with | .gd => 0 | .ie => 2 | .desc => 4
    let col := 3 + i + if u.slot.name == ascii "s5_x" then 0 else 1
    let actual := TlsUse.Runtime.execute u mem m bias bs tp resolver
    ensure (actual.isSome && actual == uses[col]?) "imported TLS address"
    seen := col :: seen
  ensure (seen.eraseDups.length == 6) "missing TLS model"

def main (args : List String) : IO Unit := do
  let file :: trace :: objects := args | throw (IO.userError "expected IMAGE TRACE OBJECTS")
  let (bias::own::id::resolver::helper::overrides) :: cells :: rows ←
    (← IO.FS.lines trace).toList.mapM parseLine | throw (IO.userError "missing TLS metadata")
  let some (tp :: ownBase :: base :: rest) := rows.head? | throw (IO.userError "no threads")
  let dep := (← IO.ofExcept (TlsUse.Dso.read (← IO.FS.readBinFile "tls.so") id (tp-base))).mod
  let early ← match overrides, rest.drop 9 with
    | [], [] => pure []
    | [i], [addr] => do
      let m ← IO.ofExcept (Tls.provider (← IO.FS.readBinFile "override.so") i (tp-addr))
      pure [m]
    | _, _ => throw (IO.userError "invalid preloaded TLS trace")
  let inputs ← objects.mapM fun (path : String) => IO.FS.readBinFile path
  let prepared ← IO.ofExcept (TlsUse.prepare (ascii "mixed.so") inputs [dep.file] true none
    {relro := true, packRelative := true})
  let x := {prepared with modules := [dep]}
  let b ← IO.FS.readBinFile file
  let c ← IO.ofExcept (TlsUse.audit x b)
  let cfg : Runtime.Config := ⟨.now,false,fun _ _ => 0,0,fun _ => none,resolver⟩
  let service := TlsUse.indexOf x.job.imports TlsUse.resolverName
  let call := fun r : Runtime.Record => (r.kind == 6 || r.kind == 7) && r.index == service
  let other := fun r => Runtime.Action.data (Runtime.word (if call r then helper else 0))
  let t ← IO.ofExcept (TlsUse.Runtime.trace c cfg other own (tp-ownBase) early)
  let mem := t.mem []
  let rs := (TlsUse.requests x).filter fun r => call r || [16,17,18,36].contains r.kind
  let loaded := rs.flatMap fun r =>
    [r.offset,Elf.peek 8 mem r.offset] ++
      if r.kind == 36 || (r.kind == 16 && r.index == 0) then [Elf.peek 8 mem (r.offset+8)] else []
  ensure (helper > 0 && (rs.filter call).length == 2 && cells == loaded) "loaded TLS cells"
  let init := Tls.template b (TlsLocal.segment c.obj)
  let bs := (← rows.mapM (blocks init own dep early (tp-ownBase))).flatten
  ensure (rows.length == 4 && Tls.layout bs) "overlapping thread blocks"
  for row in rows do compare x mem bs bias resolver row
  IO.println s!"Verified TLS words and 36 addresses across {bs.length} live blocks"
