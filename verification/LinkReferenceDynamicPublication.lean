import DynInvocation
import LinkReferenceDynamicGcDataJob
import LinkReferenceDynamicData
import LinkReferenceDynamicPublicationTables

/-! Feed a captured Bald command to the dynamic writer. Both readers
locate the contribution independently. A physical native ordinal need
not be an ordinal in the fresh reference file. -/
namespace LinkReference.Dynamic.Publication
open Relr.Dynamic Compare

def prepare (r : Invocation.Request) : Except String (String × Job) := do
  let c ← Invocation.parse r
  let p ← Invocation.predict r
  let os := p.plan.os.map fun o => (false,InputFile.raw o.b)
  let ds := c.job.libraries.map fun b => (c.job.opts.asNeeded,InputFile.raw b)
  let order := if c.job.opts.cmd.lld then Selection.Order.lld else .gnu
  let j ← GcData.prepare order (os ++ ds) [] (ascii c.output) (output := {relro := true})
  return (c.output,j)

def readRows (b : ByteArray) : Except String (List Parity.Request) := do
  let img ← Parity.parseObject ⟨b,0,none⟩
  Parity.requests img false

def key (q : Parity.Request) :=
  (q.index,q.row.raw,q.row.site,q.row.explicitAddend)

def rebase (a b x : Nat) := (x+2^64+b-a)%2^64

def translate (l n : Mixed.Image) (a b : Nat) (q : Parity.Request) : Parity.Request :=
  let d := q.row.explicitAddend
  {q with index := ordinal l n q.index, row := {q.row with
    site := b+(q.row.site-a), explicitAddend := if q.row.raw == 8 then rebase a b d else d}}

def AtSite (o : Dso) (q : Parity.Request) :=
  let p := q.row.site
  let d := q.row.explicitAddend
  (q.row.raw = 8 ∧ q.index = 0 ∧ Request.mk p (.relative d) ∈ o.rs) ∨
  (q.row.raw = 1 ∧ q.index ≠ 0 ∧ ∃ s ∈ o.symbols[q.index]?.toList,
    Request.mk p (.absolute s d) ∈ o.rs)

instance (o q) : Decidable (AtSite o q) := by
  unfold AtSite
  infer_instance

variable {j : Job} {b : ByteArray}

/-- Compare every literal, including alignment padding. The separate
record check below accounts for every relocated word. -/
def touched (o : Dso) (p : Nat) := o.rs.any fun r => r.site ≤ p && p < r.site+8

def literals (g : Group j b) : Except String (List Nat) := do
  let (p,n) ← region j g.main
  if Separate g.main p n then
    let mem := (g.after g.main []).mem
    return (List.range n).map fun i => if touched g.main (p+i) then 256 else mem (p+i)
  throw "PLT writes overlap data"

def base (a : Agreement j b literals) :=
  ((region j a.left.main).toOption.map Prod.fst).getD 0

def relatedWord (x y kind u v : Nat) :=
  if kind = 8 then v = rebase x y u else v = u

def readWord (g : Group j b) (q : Parity.Request) (xs : List Request) :=
  Relr.Elf.peek 8 (g.after g.main xs).mem q.row.site

def translated (a : Agreement j b literals) (e : ProofInput.Evidence) :=
  translate (image a.left.main) e.result.mixed (base a) e.result.plan.row.v

def Pair (a : Agreement j b literals) (e : ProofInput.Evidence) (q z : Parity.Request) :=
  let x := base a
  let y := e.result.plan.row.v
  key z = key (translated a e q) ∧
  y ≤ z.row.site ∧ z.row.site+8 ≤ y+e.result.plan.payload.length ∧
  AtSite a.right.main z ∧
  relatedWord x y q.row.raw (readWord a.left q []) (readWord a.right z [])

instance (a : Agreement j b literals) (e q z) : Decidable (Pair a e q z) := by
  unfold Pair relatedWord
  infer_instance

def Covers (a : Agreement j b literals) (e : ProofInput.Evidence) (rows : List Parity.Request) :=
  ∀ i ∈ List.range e.result.plan.payload.length,
    let p := base a+i
    touched a.left.main p = touched a.right.main (e.result.plan.row.v+i) ∧
    (touched a.left.main p → ∃ q ∈ rows, q.row.site ≤ p ∧ p < q.row.site+8)

instance (a : Agreement j b literals) (e rows) : Decidable (Covers a e rows) := by
  unfold Covers
  infer_instance

def Matches (a : Agreement j b literals) (e : ProofInput.Evidence) (rows : List Parity.Request) :=
  let p := e.result.plan
  let x := base a
  (region j a.left.main).toOption = some (x,p.payload.length) ∧
  (region j a.right.main).toOption = some (p.row.v,p.payload.length) ∧
  Tables (image a.left.main) e.result.mixed x p.row.v ∧
  Tables (image a.right.main) e.result.mixed p.row.v p.row.v ∧
  (rows.map (key ∘ translated a e)).Perm (e.result.records.map key) ∧ rows ≠ [] ∧
  rows.length = a.left.main.rs.length ∧ rows.length = a.right.main.rs.length ∧
  Covers a e rows ∧
  ∀ iq ∈ rows.indexed, iq.2.ordinal = iq.1 ∧ iq.2.plt = false ∧
    x ≤ iq.2.row.site ∧ iq.2.row.site+8 ≤ x+p.payload.length ∧ AtSite a.left.main iq.2 ∧
    ∃ z ∈ e.result.records, Pair a e iq.2 z

instance (a : Agreement j b literals) (e rows) : Decidable (Matches a e rows) := by
  unfold Matches
  infer_instance

structure Certificate (r : Invocation.Request) (b : ByteArray) where
  name : String
  job : Job
  inputs : prepare r = .ok (name,job)
  pair : Agreement job b literals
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
      let a ← compareWith j b literals
      match decoded : readRows a.reference with
      | .error err => throw err
      | .ok rows =>
        if ok : Matches a e rows then return ⟨name,j,prep,a,e,native,rows,decoded,ok⟩
        throw "dynamic publication differs from the captured command"

end LinkReference.Dynamic.Publication
