import LinkReferenceFrameStream
import LinkReferenceTlsAudit

/-! Audit the code using the ordinary static load contract. Unwind
sections have no single placement after GC. Recover their live records
at the actual code addresses and verify the loader-visible index. -/
namespace LinkReference.Frames.Audit
open LinkPlan LinkObjects Relr.Elf

structure Input where
  job : Job
  tls : List Part
  raw : List Frames.Record

def Input.records (x : Input) := Runtime.ScriptFrames.retain x.job.parts x.raw

/-- Keep every record whose target section survived GC, including
multiple functions with different addends in the same contribution. -/
def prepare (r : Request) : ResultOf Input := do
  let (j,files) ← Runtime.input r
  need r.options.script.isNone "scripted runtime images require --check"
  let (frames,parts) := j.parts.partition (·.block.unwind)
  let (tls,ps) := parts.partition (fun p => isTls p.flags)
  let records := (← frames.mapM (Frames.read files)).flatten
  let src := {j.source with blocks := ps.map Part.block, gc := false}
  return ⟨{j with source := src, parts := ps},tls,records⟩

def placed (l : Layout) (r : Frames.Record) : Frames.Live :=
  ⟨⟨(atId l r.code).address+r.addend,r.len⟩,r.instructions⟩

def InCode (x : Input) :=
  ∀ r ∈ x.records, ∃ p ∈ x.job.parts, p.block.id = r.code ∧
    partPermissions p = 5 ∧ p.zeroFill = false ∧ 0 < r.len ∧ r.addend+r.len ≤ p.size

instance (x) : Decidable (InCode x) := by
  unfold InCode
  infer_instance

structure Certificate (x : Input) (b : ByteArray) where
  layout : Layout
  block : Tls.Audit.Template
  supported : Supported (Tls.Audit.code x.job block)
  extents : InCode x
  implements : Implements (Tls.Audit.code x.job block) layout b
  template : Tls.Audit.Valid b x.tls layout block
  contained : Contained (Tls.Audit.withParts x.job x.tls block)
  fields : ValidAt (Tls.Audit.withParts x.job x.tls block).source layout b
  tables : Unwind.Tables
  decoded : Stream.read b x.records.length = .ok tables
  correct : Stream.Correct b (x.records.map (placed layout)) tables

def check (x : Input) (b : ByteArray) (l : Layout) (tpl : Tls.Audit.Template) :
    ResultOf (Certificate x b) := do
  let body := Tls.Audit.code x.job tpl
  let tls := Tls.Audit.withParts x.job x.tls tpl
  if scope : Supported body ∧ InCode x ∧ Contained tls then
    if ht : Tls.Audit.Valid b x.tls l tpl then
      if ok : verifyAt body l b ∧ validateAt tls.source l b then
        match h : Stream.read b x.records.length with
        | .error e => throw e
        | .ok t =>
          if good : Stream.Correct b (x.records.map (placed l)) t then
            return ⟨l,tpl,scope.1,scope.2.1,(verifyAt_iff ..).mp ok.1,ht,scope.2.2,
              (validateAt_iff ..).mp ok.2,t,h,good⟩
          throw "wrong live frames, unwind program or index order"
      throw "observed bytes or load map do not implement runtime code"
    throw "TLS template does not cover the selected contributions"
  throw "unsupported code or FDE range"

structure Accepted (r : Request) (b : ByteArray) where
  input : Input
  ready : prepare r = .ok input
  verified : Certificate input b

def audit (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf (Accepted r b) := do
  match h : prepare r with
  | .error e => throw e
  | .ok x =>
    let block ← Tls.Audit.extract b
    let l ← Tls.Audit.locate x.job x.tls block b stripped
    return ⟨x,h,← check x b l block⟩

end LinkReference.Frames.Audit
