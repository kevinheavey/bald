import LinkReferenceFrameStream
import LinkReferenceRuntimeImage
import LinkAudit

/-! Audit the code using the ordinary static load contract. Unwind
sections have no single placement after GC. Recover their live records
at the actual code addresses and verify the loader-visible index. -/
namespace LinkReference.Frames.Audit
open LinkPlan LinkObjects Relr.Elf

structure Input where
  job : Job
  raw : List Frames.Record

def Input.records (x : Input) := Runtime.ScriptFrames.retain x.job.parts x.raw

/-- Keep every record whose target section survived GC, including
multiple functions with different addends in the same contribution. -/
def prepare (r : Request) : ResultOf Input := do
  let (j,files) ← Runtime.input r
  need (r.options.script.isNone && !j.parts.any (fun p => isTls p.flags))
    "scripted runtime and TLS images require --check"
  let (frames,ps) := j.parts.partition (·.block.unwind)
  let records := (← frames.mapM (Frames.read files)).flatten
  let src := {j.source with blocks := ps.map Part.block, gc := false}
  return ⟨{j with source := src, parts := ps},records⟩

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
  supported : Supported x.job
  extents : InCode x
  implements : Implements x.job layout b
  tables : Unwind.Tables
  decoded : Stream.read b x.records.length = .ok tables
  correct : Stream.Correct b (x.records.map (placed layout)) tables

def check (x : Input) (b : ByteArray) (l : Layout) : ResultOf (Certificate x b) := do
  need ((loads b).all (·.segment.kind != 7)) "unexpected PT_TLS"
  if scope : Supported x.job ∧ InCode x then
    if ok : verifyAt x.job l b then
      match h : Stream.read b x.records.length with
      | .error e => throw e
      | .ok t =>
        if good : Stream.Correct b (x.records.map (placed l)) t then
          return ⟨l,scope.1,scope.2,(verifyAt_iff ..).mp ok,t,h,good⟩
        throw "wrong live frames, unwind program or index order"
    throw "observed bytes or load map do not implement runtime code"
  throw "unsupported code or FDE range"

structure Accepted (r : Request) (b : ByteArray) where
  input : Input
  ready : prepare r = .ok input
  verified : Certificate input b

def audit (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf (Accepted r b) := do
  match h : prepare r with
  | .error e => throw e
  | .ok x =>
    let l ← if stripped then do
        let some l := Stripped.placements x.job b | throw "unlocated runtime code"
        pure l
      else LinkObjects.placements x.job b
    return ⟨x,h,← check x b l⟩

end LinkReference.Frames.Audit
