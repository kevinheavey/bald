import LinkReferenceArchAudit
import LinkReferenceScriptData

/-! Script symbols and generated data depend on the final sizes of the
instruction contributions. Reserve names before archive search. Rebuild
from original inputs after a change to a computed assignment. -/
namespace LinkReference.Arch.Script
open LinkObjects LinkResolve Relr.Elf ScriptSymbols

structure Target where
  file : Option ByteArray
  stripped : Bool

def Target.headers (t : Target) := t.file.map Packing.ScriptLayout.tableSize

/-- The producer chooses widths. During an audit the candidate can
use a longer encoding. In either case the script runs on those sizes. -/
def Target.observe (t : Target) (p : InputPlan) : ResultOf Job := do
  let some b := t.file | return ← p.finish
  return (← Infer.discover p b t.stripped).1.job

/-- An ASSERT can be true only after an instruction shrinks or a
veneer grows. In that case try the edited sizes during reservation
as well. Provisional values never suffice for the final replay. -/
def Target.preview (t : Target) (p : InputPlan) : ResultOf Job :=
  if (evaluate p.job t.headers).isSome then pure p.job else t.observe p

/-- Classify the output from the selected input sections before
inserting the private ET_REL. Measure its fields after insertion and
relaxation. Only the initial reservation may use provisional sizes. -/
def Target.words (t : Target) (trial : Bool) (base : InputPlan)
    (append : ByteArray → ResultOf InputPlan) : ResultOf InputPlan := do
  let observe : Option InputPlan → ResultOf Job := fun
    | none => pure base.job
    | some p => if trial then t.preview p else t.observe p
  -- Instruction sizing already consults layout. Hide the provisional
  -- marker width before planning edits, including during inference.
  let result ← ScriptData.materialize base.arch.machine base.arch.flags base.job.options t.headers
    (none : Option InputPlan) (fun b => some <$> append b) observe fun x =>
      observe (x.map fun p => {p with job := ScriptData.sizing p.job})
  return result.getD base

abbrev Build := Bool → LinkOptions → ResultOf InputPlan
abbrev State := List Nat × List (List Nat × Nat × Option AssignmentOwner)

def sameInputs (a b : Job) : Prop :=
  (select a.source.input).map Object.fileSlot = (select b.source.input).map Object.fileSlot ∧
    a.parts.map (·.block.id) = b.parts.map (·.block.id)

instance (a b : Job) : Decidable (sameInputs a b) := by
  unfold sameInputs
  infer_instance

/-- Rebuilding must install the measured definitions both in the
directory inputs and in the resolver used by the instruction fields. -/
def Bound (j : Job) (xs : List Assignment) : Prop :=
  ∀ a ∈ xs, view a ∈ j.options.definitions.map view ∧
    lookup j.source.input (key a.name.bytes) = some a.defn

instance (j : Job) (xs : List Assignment) : Decidable (Bound j xs) := by
  unfold Bound
  infer_instance

/-- Count possible site widths conservatively. AArch64 branches can
acquire a veneer and GOT pairs can become direct. A repeated state is
rejected immediately, even if this upper bound is much larger. -/
def variants (p : InputPlan) : Nat :=
  p.rows.foldl (fun n r =>
    if r.relax || r.code == 43 then n * (r.width + 1)
    else if r.code == 282 || r.code == 283 || r.code == 311 then n*2
    else n) 1

def Target.settle (t : Target) (opt : LinkOptions) (build : Build) (ds : List ScriptSymbols.Declaration)
    (initial previous : Job) (seen : List State) : Nat → ResultOf InputPlan
  | 0 => throw "unstable architecture script values"
  | fuel+1 => do
    let xs ← measure previous ds t.headers
    let state : State := (previous.parts.map (·.block.id),xs.map view)
    need (decide (state ∉ seen)) "cyclic architecture script values"
    let p ← build false (supply opt xs)
    need (decide (sameInputs initial p.job)) "script values changed input selection"
    let last ← t.observe p
    need (decide (Bound last xs)) "script binding lost during instruction layout"
    if decide (stable previous last ds xs t.headers) then return p
    t.settle opt build ds initial last (state::seen) fuel

def Target.resolve (t : Target) (opt : LinkOptions) (build : Build) : ResultOf InputPlan := do
  let ds ← declarations opt
  if ds.isEmpty then return ← build false opt
  let first ← build true (supply opt (ds.map placeholder))
  t.settle opt build ds first.job (← t.preview first) [] (variants first + 1)

end LinkReference.Arch.Script
