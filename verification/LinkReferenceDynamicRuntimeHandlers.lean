import LinkReferenceDynamicRuntimeDispatch
import LinkReferenceDynamicRuntimeVtables

/-! Compare every handler independently. Associate the source LSDA
with the reference FDE before following the candidate's pointers.
No frame may gain or lose a personality. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf

variable {x : Subject} {b : ByteArray}

def sourceFor (x : Subject) (m : Correspondence) :=
  (sources x).find? (·.body.row == m.first.frame.row)

def regions (x : Subject) (ms : List Correspondence) :=
  ms.filterMap fun m => (sourceFor x m).map fun a =>
    (m.second.frame.lsda,m.second.frame.lsda+a.body.payload.length)

def Coverage (p : Program x b) :=
  let inputs := (sources x).map (·.body.row)
  inputs.Nodup ∧ (∀ r ∈ inputs, r ∈ p.ranges.hits.map (·.first.frame.row)) ∧
  (regions x p.ranges.hits).Pairwise (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)

instance (p : Program x b) : Decidable (Coverage p) := by unfold Coverage; infer_instance

def Same (p : Program x b) (l : Classes p.left) (r : Classes p.right) (m : Correspondence) :=
  match sourceFor x m with
  | none => m.first.frame.kind = Kind.regular ∧ m.second.frame.kind = Kind.regular
  | some a =>
    (∃ t ∈ a.table, a.Valid t) ∧
    Attached p.ranges.left l true m.first.frame a ∧
    Attached p.ranges.right r false m.second.frame a ∧
    ∀ t ∈ a.body.types, weakType p.left m.first.frame a t = weakType p.right m.second.frame a t

instance (p : Program x b) (l r m) : Decidable (Same p l r m) := by
  unfold Same
  split <;> infer_instance

structure Agreement (x : Subject) (b : ByteArray) extends Program x b where
  allHandlers : Coverage toProgram
  referenceTypes : Classes left
  otherTypes : Classes right
  firstTables : InstalledTables referenceTypes true
  secondTables : InstalledTables otherTypes false
  bindings : referenceTypes.nodes.map (linkage left.obj left.rows) =
    otherTypes.nodes.map (linkage right.obj right.rows)
  same : ∀ m ∈ ranges.hits, Same toProgram referenceTypes otherTypes m

def compare (x : Subject) (b : ByteArray) (libs : List ByteArray := []) :
    Except String (Agreement x b) := do
  let p ← program x b libs
  let ⟨all⟩ ← Extended.require (Coverage p) "unexpected or overlapping runtime handlers"
  let l ← classes p.left
  let r ← classes p.right
  let ⟨lt⟩ ← Extended.require (InstalledTables l true) "invalid reference vtable"
  let ⟨rt⟩ ← Extended.require (InstalledTables r false) "different runtime vtable"
  let ⟨names⟩ ← Extended.require (l.nodes.map (linkage p.left.obj p.left.rows) =
    r.nodes.map (linkage p.right.obj p.right.rows)) "changed class interposition"
  let ⟨same⟩ ← Extended.require (∀ m ∈ p.ranges.hits, Same p l r m)
    "different runtime personality, LSDA or catch type"
  return ⟨p,all,l,r,lt,rt,names,same⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
