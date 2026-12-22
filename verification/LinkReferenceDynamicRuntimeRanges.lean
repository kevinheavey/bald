import LinkReferenceDynamicRuntimeExtra
import LinkReferenceDynamicRuntimeCallbacks

/-! Match every input PC range with a distinct FDE and its complete
caller. The two directories can have different PC orders and the
physical records can be grouped differently. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open LinkObjects.Unwind (Span)

structure Visit where
  caller : Position
  frame : Frame

variable {x : Subject} {b : ByteArray} {s : Scan x b}

def Visit.Valid (v : Visit) (d : Catalog s) (ref : Bool) :=
  Caller s ref v.caller ∧ v.frame ∈ d.frames ∧ v.frame.kind ≠ .startup ∧
  v.frame.row.span = ⟨v.caller.address,v.caller.label.size⟩

instance Visit.decideValid (v : Visit) (d : Catalog s) (ref) : Decidable (v.Valid d ref) := by
  unfold Visit.Valid
  infer_instance

def visit (d : Catalog s) (syms : List Objects.Symbol) (ref : Bool) (l : RuntimeLabel) :
    Except String Visit := do
  let p ← position x s.obj syms ref l
  let some f := d.frames.find? (·.row.span.start == p.address) | throw "missing runtime frame"
  return ⟨p,f⟩

def Complete (d : Catalog s) (ref : Bool) (vs : List Visit) :=
  (vs.map (·.caller.address)).Nodup ∧ (∀ v ∈ vs, v.Valid d ref) ∧
  ∀ f ∈ d.frames, f ∈ vs.map Visit.frame ∨
    (ref = false ∧ (Generated s f ∨ ∃ h ∈ helpers x, Retained s f h))

instance (d : Catalog s) (ref vs) : Decidable (Complete d ref vs) := by
  unfold Complete
  infer_instance

-- Keep the diagnostic predicate outside the dependent branch below.
-- Otherwise specialization can recompute Complete for every visit.
@[noinline] def invalidCaller (d : Catalog s) (ref : Bool) (vs : List Visit) :=
  vs.find? fun v => !decide (v.Valid d ref)

/-- Check each caller once on the success path. On rejection, find the
specific failed visit before diagnosing extra or repeated frames. -/
def complete (d : Catalog s) (ref : Bool) (vs : List Visit) (err : String) :
    Except String (PLift (Complete d ref vs)) := do
  if h : Complete d ref vs then return ⟨h⟩
  if let some v := invalidCaller d ref vs then
    throw s!"different frame or caller {String.ofList (v.caller.label.name.map Char.ofNat)}"
  throw err

def label (x : Subject) (base : Nat) (a : Span) : Except String RuntimeLabel := do
  let some l := x.labels.find? fun f =>
    f.kind == 2 && f.label == ".text" && base+f.offset == a.start && f.size == a.size
    | throw s!"no sized function for runtime frame at {a.start} of size {a.size}"
  return l

structure Correspondence where
  first : Visit
  second : Visit

def Correspondence.agree (m : Correspondence) :=
  m.first.caller.label = m.second.caller.label ∧ m.first.frame.ops = m.second.frame.ops

instance (m : Correspondence) : Decidable m.agree := by unfold Correspondence.agree; infer_instance

structure Alignment (p : Pair x b) where
  left : Catalog p.left
  right : Catalog p.right
  hits : List Correspondence
  planned : hits.map (·.first.frame.row.span) = x.job.ranges
  first : Complete left true (hits.map (·.first))
  second : Complete right false (hits.map (·.second))
  equal : ∀ m ∈ hits, m.agree

def align (p : Pair x b) : Except String (Alignment p) := do
  let left ← inspect p.left
  let right ← inspect p.right
  let labels ← x.job.ranges.mapM (label x x.text)
  let syms := p.right.syms
  let hits ← labels.mapM fun l => do
    return Correspondence.mk (← visit left [] true l) (← visit right syms false l)
  let ⟨plan⟩ ← Extended.require (hits.map (·.first.frame.row.span) = x.job.ranges)
    "different runtime frame coverage"
  let ⟨first⟩ ← complete left true (hits.map (·.first))
    "unmatched reference frame"
  let ⟨second⟩ ← complete right false (hits.map (·.second))
    "unmatched candidate frame"
  let ⟨same⟩ ← Extended.require (∀ m ∈ hits, m.agree) "different runtime CFA program"
  return ⟨left,right,hits,plan,first,second,same⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
