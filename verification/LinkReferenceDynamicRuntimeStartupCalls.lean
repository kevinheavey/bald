import LinkReferenceDynamicRuntimeFragments
import LinkReferenceDynamicRuntimeCode
import LinkReferenceDynamicArrays

/-! Compare calls inside DT_INIT and DT_FINI with the ordered
requests recorded at the original ET_REL fields. Physical program
counters, PLT positions and dynamic indices may all differ. -/
namespace LinkReference.Dynamic.RuntimeCompare.Startup
open Relr.Elf
open Relr.Dynamic.Runtime (Record)

variable {x : Subject} {b d : ByteArray}

inductive Request where
  | relative (l : RuntimeLabel)
  | imported (a : Import)
  | symbolic (l : RuntimeLabel) (e : Export)

def named (x : Subject) (sym : Nat) : Option Request := do
  guard (0 < sym)
  if let some a := x.job.imports[sym-1]? then
    guard (a.kind == 2)
    return .imported a
  let e ← x.job.exports[sym-x.job.imports.length-1]?
  guard (e.kind == 2)
  let l ← x.labels.find? fun f => f.kind == 2 && f.name == e.name && f.offset == e.value
  return .symbolic l e

def request (x : Subject) (field : Nat) : Option Request := do
  let ds := x.job.direct.filter fun r => r.source == ".text" && r.offset == field
  let cs := x.job.calls.filter fun r => r.source == ".text" && r.offset == field
  match ds,cs with
  | [r],[] =>
    let off := (r.value : Int) + r.addend + 4
    guard (r.label == ".text" && 0 ≤ off)
    let l ← x.labels.find? fun f => f.kind == 2 && f.label == r.label && f.offset == off.toNat
    return .relative l
  | [],[r] =>
    guard (r.addend == 2^64-4)
    named x r.sym
  | _,_ => none

def Transfer (s : Scan x b) (ref : Bool) (p : Nat) : Request → Prop
  | .relative l =>
    ∃ q ∈ (position x s.obj s.syms ref l).toOption, q.label = l ∧ Caller s ref q ∧
      Target s.obj p q.address
  | .imported a =>
    ∃ r ∈ s.rows, r.offset = cell s.obj p false ∧ Imported s.obj r.index a ∧
      Branch s.obj s.rows p false r.offset r.index
  | .symbolic l e =>
    ∃ q ∈ (position x s.obj s.syms ref l).toOption, q.label = l ∧ Caller s ref q ∧
      ∃ r ∈ s.rows, r.offset = cell s.obj p false ∧ Exported s.obj e q.address r.index ∧
        Branch s.obj s.rows p false r.offset r.index

instance (s : Scan x b) (ref p a) : Decidable (Transfer s ref p a) := by
  cases a <;> unfold Transfer <;> infer_instance

def _root_.LinkReference.Dynamic.RuntimeCompare.Crt.view (s : Scan x b) : Crt.View := ⟨s.obj,s.rows⟩

def fields (s : Scan x b) (tag : Nat) := (Crt.trace (Crt.view s) tag).fields

def planned (x : Subject) (tag : Nat) :=
  ((x.job.routines.lookup tag).map Routine.fields).getD []

def DirectCalls (l : Scan x b) (r : Scan x d) (tag : Nat) :=
  let fs := planned x tag
  l.obj.dir.ts.lookup tag = Callbacks.routine x.job x.layout.spots tag ∧
  Crt.Checked (Crt.view l) tag ∧ Crt.Checked (Crt.view r) tag ∧
  fields l tag = fs.map (x.text + ·) ∧ (fields r tag).length = fs.length ∧
  ∀ e ∈ fs.indexed, ∃ f ∈ (fields r tag)[e.1]?, ∃ a ∈ request x e.2,
    Transfer l true (x.text+e.2) a ∧ Transfer r false f a

instance (l : Scan x b) (r : Scan x d) (tag) : Decidable (DirectCalls l r tag) := by
  unfold DirectCalls
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Startup
