import LinkReferenceDynamicTlsBatch

/-! Reopen the consumer's physical symbol and relocation tables. Check
ordinary fields, TLS instruction bytes and resolver call targets
against the same load map. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf
open Relr.Dynamic.Runtime (records)
open Relr.Dynamic.PltX86 (disp fits)

def Resolvers (x : Image) (o : Relr.Dynamic.Mixed.Image) :=
  let i := indexOf x.job.imports resolverName
  ∀ u ∈ x.sites, u.slot.model = .gd →
    (if viaGot u.callKind then u.access i ∈ x.job.fixups.indirect else u.call i ∈ x.job.calls) ∧
      o.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
      o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩)

def Bindings (x : Image) (o : Relr.Dynamic.Mixed.Image) :=
  ∀ n ∈ names x.sites, (Relr.Dynamic.Tls.lookup x.modules n).isSome = true ∧
    o.raw[indexOf x.job.imports n]? = some ⟨n,0x16,0,0,0⟩

def Publishes (x : Image) (o : Relr.Dynamic.Mixed.Image) :=
  let j := x.job
  let m := x.layout.spots
  o.dir.soname = j.soname ∧ o.dir.needed = j.needed ∧
  o.raw = expected j m ∧ o.ver.entries = j.versions.entries ∧
  Relr.Dynamic.Lazy.eager policy o.dir.ts = j.now ∧
  j.needed = needed x.modules j ∧ SearchPath j o.src.bytes o.dir ∧
  j.output.hashStyle.Matches m o.dir.ts ∧
  (∀ p ∈ j.pieces, p.content ≠ [] → Relr.Mapping.mapRange o.dir.ss o.src.bytes.size
    (addr m p.label) p.content.length = some (addr m p.label)) ∧
  Resolvers x o ∧ Bindings x o ∧
  o.ver.definitions = j.versions.definitions ∧
  o.ver.requirements = j.versions.providers.flatMap (fun n => j.versions.required.filter (·.1 == n)) ∧
  Callbacks.PublishedAt j m o.dir o.src.bytes.size

instance (x : Image) (o : Relr.Dynamic.Mixed.Image) : Decidable (Publishes x o) := by
  unfold Publishes Resolvers Bindings
  infer_instance

def Safe (x : TlsUse.Image) (o : Relr.Dynamic.Mixed.Image) (n p w : Nat) :=
  Relr.Mapping.mapRange o.dir.ss n p w = some p ∧
    ∀ r ∈ TlsUse.requests x, r.offset+TlsUse.width r ≤ p ∨ p+w ≤ r.offset

instance (x o n p w) : Decidable (Safe x o n p w) := by
  unfold Safe
  infer_instance

def Accesses (x : Image) (b : ByteArray) :=
  let m := x.layout.spots
  ∀ u ∈ x.sites,
    let p := field m u
    let got := target m x.sites u.slot (first x.job)
    fits got (p+4) ∧ number b p 4 = disp got (p+4) ∧
    Relr.Store.read (bytes b) (p-u.before.length) u.before.length = u.before ∧
    Relr.Store.read (bytes b) (p+4) u.after.length = u.after

instance (x : Image) (b : ByteArray) : Decidable (Accesses x b) := by
  unfold Accesses fits
  infer_instance

def Ordinary (x : Image) (b : ByteArray) :=
  let m := x.layout.spots
  let j := x.job
  LinkLayout.Valid ⟨b.size,j.fields m ++ j.fixups.fields m,bytes b⟩ ∧
  (∀ r ∈ j.fixups.indirect,
    let p := addr m ".text"+r.offset
    let dest := j.fixups.target m r
    r.operand.Intact b p ∧ fits dest (p+r.operand.width) ∧
      number b p 4 = disp dest (p+r.operand.width)) ∧
  (∀ r ∈ j.fixups.fixed, r.operand.Intact b (addr m ".text"+r.offset)) ∧
  (requests x).Pairwise fun a d =>
    a.offset + width a ≤ d.offset ∨ d.offset + width d ≤ a.offset

instance (x b) : Decidable (Ordinary x b) := by
  unfold Ordinary fits
  infer_instance

structure Certificate (x : Image) (b : ByteArray) where
  obj : Relr.Dynamic.Mixed.Image
  decoded : Relr.Dynamic.Mixed.image (x.job.root b) = .ok obj
  published : Publishes x obj
  present : x.layout.Present b
  protection : Protection.Matches x.job x.layout.spots b
  relocated : records obj = .ok (requests x)
  accesses : Accesses x b
  ordinary : Ordinary x b
  calls : Calls x.job x.layout.spots b
  frames : Frames.check x.job.ranges b true

def audit (x : Image) (b : ByteArray) : Except String (Certificate x b) := do
  match h : Relr.Dynamic.Mixed.image (x.job.root b) with
  | .error e => throw e
  | .ok o =>
    if pub : Publishes x o then
      if ok : x.layout.Present b then
        let prot ← Protection.check x.job x.layout.spots b
        match rs : records o with
        | .error e => throw e
        | .ok actual =>
          if same : actual = requests x then
            if sites : Accesses x b then
              if ordinary : Ordinary x b then
                if plt : Calls x.job x.layout.spots b then
                  if frames : Frames.check x.job.ranges b true then
                    return ⟨o,h,pub,ok,prot.down,by rw [rs,same],sites,ordinary,plt,frames⟩
                  throw "invalid TLS consumer unwind table"
                throw "invalid TLS resolver PLT"
              throw "invalid ordinary consumer fields"
            throw "invalid TLS instruction field"
          throw "wrong dynamic TLS relocations"
      throw "changed TLS consumer fields"
    throw "wrong TLS consumer publication"

def link (x : Image) : Except String ByteArray := do
  let some b := x.layout.build | throw "invalid TLS consumer layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsUse
