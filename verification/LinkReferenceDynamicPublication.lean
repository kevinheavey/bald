import DynInvocation
import LinkReferenceDynamicSelection
import LinkReferenceDynamicData

/-! Feed a captured Bald command to the dynamic writer. Only the selected
object bytes and the original library arguments enter the fresh link.
The two readers independently recover the same data range. -/
namespace LinkReference.Dynamic.Publication
open Relr.Dynamic Compare

def prepare (r : Invocation.Request) : Except String (String × Job) := do
  let c ← Invocation.parse r
  let p ← Invocation.predict r
  let os := p.plan.os.map fun o => (false,o.b)
  let ds := c.job.libraries.map fun b => (c.job.opts.asNeeded,b)
  let order := if c.job.opts.cmd.lld then Selection.Order.lld else .gnu
  let x ← Selection.prepare order (os ++ ds) [] none []
  let j ← prepareMany (ascii c.output) none none x.objects x.direct x.runtime
    (output := {relro := true})
  Selection.check x j.needed
  return (c.output,j)

def readRows (b : ByteArray) : Except String (List Parity.Request) := do
  let img ← Parity.parseObject ⟨b,0,none⟩
  Parity.requests img false

/-- An ordinal can change when a linker groups the relocations by symbol.
The decoded symbol index, kind, address and full addend must all agree. -/
def key (q : Parity.Request) :=
  (q.index,q.row.raw,q.row.site,q.row.explicitAddend)

def image (o : Dso) : Mixed.Image :=
  ⟨o.src,o.dir,o.raw,o.vers,o.directoryRead,o.symbolsRead,o.versionsRead,o.hashes⟩

variable {j : Job} {b : ByteArray}

def symbol (s : DynSym) := (s.name,s.info,s.visibility,s.shndx != 0,s.value)

def Tables (l n : Mixed.Image) :=
  l.dir.needed = n.dir.needed ∧ Publish.physical l = Publish.physical n ∧
  l.raw.map symbol = n.raw.map symbol ∧ l.ver.requirements.Perm n.ver.requirements ∧
  {l.ver with requirements := n.ver.requirements} = n.ver

def AtSite (o : Dso) (q : Parity.Request) :=
  let p := q.row.site
  let d := q.row.explicitAddend
  (q.row.raw = 8 ∧ q.index = 0 ∧ Request.mk p (.relative d) ∈ o.rs) ∨
  (q.row.raw = 1 ∧ q.index ≠ 0 ∧ ∃ s ∈ o.symbols[q.index]?.toList,
    Request.mk p (.absolute s d) ∈ o.rs)

instance (o q) : Decidable (AtSite o q) := by
  unfold AtSite
  infer_instance

instance (l n) : Decidable (Tables l n) := by
  unfold Tables
  infer_instance

def Matches (a : Agreement j b observeData) (e : ProofInput.Evidence) (rows : List Parity.Request) :=
  let p := e.result.plan
  (region j a.left.main).toOption = some (p.row.v,p.payload.length) ∧
  (region j a.right.main).toOption = some (p.row.v,p.payload.length) ∧
  Tables (image a.left.main) e.result.mixed ∧ Tables (image a.right.main) e.result.mixed ∧
  (rows.map key).Perm (e.result.records.map key) ∧ rows ≠ [] ∧
  rows.length = a.left.main.rs.length ∧ rows.length = a.right.main.rs.length ∧
  ∀ iq ∈ rows.indexed, iq.2.ordinal = iq.1 ∧ iq.2.plt = false ∧
    p.row.v ≤ iq.2.row.site ∧ iq.2.row.site+8 ≤ p.row.v+p.payload.length ∧
    AtSite a.left.main iq.2 ∧ AtSite a.right.main iq.2

instance (a : Agreement j b observeData) (e rows) : Decidable (Matches a e rows) := by
  unfold Matches
  infer_instance

structure Certificate (r : Invocation.Request) (b : ByteArray) where
  name : String
  job : Job
  inputs : prepare r = .ok (name,job)
  pair : Agreement job b observeData
  native : ProofInput.Evidence
  checked : Invocation.check r name b = .ok native
  rows : List Parity.Request
  decoded : readRows pair.reference = .ok rows
  matchesPlan : Matches pair native rows

def check (r : Invocation.Request) (b : ByteArray) : Except String (Certificate r b) := do
  match prep : prepare r with
  | .error e => throw e
  | .ok (name,j) =>
    match native : Invocation.check r name b with
    | .error e => throw e
    | .ok e =>
      let a ← compareWith j b observeData
      match decoded : readRows a.reference with
      | .error err => throw err
      | .ok rows =>
        if ok : Matches a e rows then return ⟨name,j,prep,a,e,native,rows,decoded,ok⟩
        throw "dynamic publication differs from the captured command"

end LinkReference.Dynamic.Publication
