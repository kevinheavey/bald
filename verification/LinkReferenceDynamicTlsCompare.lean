import LinkReferenceDynamicIbt
import LinkReferenceDynamicTlsCompareCode

/-! Eagerly bound, unversioned TLS callers with direct TLS providers
and the x86-64 glibc resolver. The two consumers share no coordinates,
dynamic symbol numbers, GOT slot order or relocation table order. -/
namespace LinkReference.Dynamic.TlsCompare
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record records Config Action Call word valid)
open TlsUse (Use)

/-- Eager consumers whose only ordinary PLT or GOT entries are
for the resolver have a more restrictive relocation vocabulary. -/
def dedicated (x : TlsUse.Image) :=
  let j := x.job
  let service := fun i => 0 < i && j.imports[i-1]? == some TlsUse.service
  j.now && !x.sites.isEmpty && x.localSites.isEmpty && x.staticSites.isEmpty && !j.exports.any (·.kind == 6) &&
    j.pointers.isEmpty && j.fixups.pointers.isEmpty &&
    j.imports.all (fun a => a.kind == 6 || a == TlsUse.service) &&
    j.jumps.all service && j.fixups.slots.all service

def Allowed (x : TlsUse.Image) (o : Image) (r : Record) :=
  r.addend = 0 ∧
  (if r.kind == 6 || r.kind == 7 then
    Service o r.index ∧ r.plt = (r.kind == 7)
  else
    [16,17,18,36].contains r.kind = true ∧ (r.plt = true → r.kind = 36) ∧
    ∃ n ∈ TlsUse.names x.sites, o.raw[r.index]? = some ⟨n,0x16,0,0,0⟩ ∧
      o.ver.entries[r.index]? = some none)

def Typed (x : TlsUse.Image) (o : Image) (rs : List Record) :=
  x.job.now = true ∧ x.localSites.isEmpty = true ∧ x.staticSites.isEmpty = true ∧ x.sites ≠ [] ∧
  o.src.elfType = 3 ∧ o.dir.soname = x.job.soname ∧ o.dir.needed = x.job.needed ∧
  o.dir.needed = TlsUse.needed x.direct x.job ∧
  Relr.Dynamic.Lazy.eager policy o.dir.ts = true ∧ Relr.Dynamic.validTags 62 false o.dir.ts true = true ∧
  o.ver.locals.all (· == 0) = true ∧ o.ver.hiddenGlobals = [] ∧
  (o.raw.map (·.name)).Nodup ∧ (∀ r ∈ rs, Allowed x o r) ∧
  rs.Pairwise (fun r s => r.offset + TlsUse.width r ≤ s.offset ∨ s.offset + TlsUse.width s ≤ r.offset)

instance (x o rs) : Decidable (Typed x o rs) := by
  unfold Typed Allowed
  infer_instance

def Checked (x : TlsUse.Image) (o : Image) (rs : List Record) (hits : List (Use × Access)) :=
  hits.map Prod.fst = x.sites ∧ ∀ h ∈ hits,
    Caller x o rs h.1 h.2.pc = true ∧ h.2.Installed o rs h.1

instance (x o rs hits) : Decidable (Checked x o rs hits) := by
  unfold Checked
  infer_instance

structure Scan (x : TlsUse.Image) (b : ByteArray) where
  obj : Image
  rows : List Record
  hits : List (Use × Access)
  physical : Relr.Dynamic.Mixed.image (x.job.root b) = .ok obj
  decoded : records obj = .ok rows
  typed : Typed x obj rows
  checked : Checked x obj rows hits
  protection : Ibt.Compatible x.job b obj rows

def inspect (x : TlsUse.Image) (b : ByteArray) : Except String (Scan x b) := do
  match ho : Relr.Dynamic.Mixed.image (x.job.root b) with
  | .error e => throw e
  | .ok o =>
    match hr : records o with
    | .error e => throw e
    | .ok rs =>
      if ht : Typed x o rs then
        let hits ← x.sites.mapM fun u => do return (u,← locate x o rs u)
        if ok : Checked x o rs hits then
          if props : Ibt.Compatible x.job b o rs then return ⟨o,rs,hits,ho,hr,ht,ok,props⟩
          throw "different GNU properties or split PLT"
        throw "changed TLS caller, slot or resolver"
      throw "expected an eagerly bound TLS consumer with matching dependencies and disjoint requests"

variable {x : TlsUse.Image} {b : ByteArray}

/-- The only non-TLS cells are checked resolver entries. Addresses
are parameters since the glibc interpreter is external to the link. -/
def other (helper : Nat) (_ : Record) := Action.data (word helper)

structure Run (s : Scan x b) (cfg : Config) (helper : Nat) where
  cells : List Relr.Dynamic.Runtime.Cell
  compiled : s.rows.mapM (TlsUse.Runtime.lower x.modules s.obj cfg 0 (other helper)) = .ok cells
  safe : valid cells
  widths : cells.map (fun c => (c.site,c.size)) = s.rows.map (fun r => (r.offset,TlsUse.width r))
  bound : 0 < helper ∧ helper < 2^64 ∧ 0 < cfg.descriptor ∧ cfg.descriptor < 2^64

def run (s : Scan x b) (cfg : Config) (helper : Nat) : Except String (Run s cfg helper) := do
  match h : s.rows.mapM (TlsUse.Runtime.lower x.modules s.obj cfg 0 (other helper)) with
  | .error e => throw e
  | .ok cells =>
    if safe : valid cells then
      if w : cells.map (fun c => (c.site,c.size)) = s.rows.map (fun r => (r.offset,TlsUse.width r)) then
        if bound : 0 < helper ∧ helper < 2^64 ∧ 0 < cfg.descriptor ∧ cfg.descriptor < 2^64 then
          return ⟨cells,h,safe,w,bound⟩
        throw "missing glibc resolver"
      throw "wrong TLS cell width"
    throw "conflicting TLS cells"

def Run.mem {s : Scan x b} {cfg : Config} {helper : Nat} (t : Run s cfg helper) (calls : List Call) :=
  Relr.Dynamic.Runtime.loaded (initial s.obj) t.cells calls

def Access.execute (a : Access) (u : Use) (mem : Relr.Store.File) (bias : Nat)
    (bs : List Relr.Dynamic.Tls.Block) (tp resolver : Nat) :=
  let p := a.field u
  let slot := Relr.Dynamic.PltX86.rip (bias+(p+4)) (peek 4 mem p)
  TlsUse.Runtime.readAddress (a.model u) mem (slot-bias) bs tp resolver

def witness : Config := ⟨.now,false,fun _ _ => 0,0,fun _ => none,1⟩

structure Agreement (x : TlsUse.Image) (b : ByteArray) where
  reference : ByteArray
  linked : TlsUse.link x = .ok reference
  left : Scan x reference
  right : Scan x b
  leftRun : Run left witness 2
  rightRun : Run right witness 2
  resolved : ∀ u ∈ x.sites, (Relr.Dynamic.Tls.lookup x.modules u.slot.name).isSome = true
  providers : (x.modules.map (·.id)).Nodup ∧ ∀ m ∈ x.modules, TlsUse.Runtime.Supplied m

def compare (x : TlsUse.Image) (b : ByteArray) : Except String (Agreement x b) := do
  match h : TlsUse.link x with
  | .error e => throw e
  | .ok ref =>
    let l ← inspect x ref
    let r ← inspect x b
    if hp : (∀ u ∈ x.sites, (Relr.Dynamic.Tls.lookup x.modules u.slot.name).isSome = true) ∧
        (x.modules.map (·.id)).Nodup ∧ ∀ m ∈ x.modules, TlsUse.Runtime.Supplied m then
      -- Exercise both schedules with one witness placement.
      let tl ← run l witness 2
      let tr ← run r witness 2
      return ⟨ref,h,l,r,tl,tr,hp.1,hp.2⟩
    throw "invalid TLS module assignment"

end LinkReference.Dynamic.TlsCompare
