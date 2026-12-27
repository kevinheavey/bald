import DriverDrainBridge
import DriverProductionDuplicateControls
import ShardListsCases

/-! The existing GNU observer and translated walk supply the errors in the
second shard. The first skips the symbol. Stale frame errors distinguish a
failed overwrite even on the empty shard. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
open _root_.bald_resolve_shard_state (ShardOut)
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
namespace LinkReference.Equivalence.DriverProductionDuplicate.Drain.Controls
open private observer from DriverProductionDuplicateControls

private def input : Inputs (σ := Unit) :=
  let obj := fun k =>
    { file k (symbol 0x10#u8) with gsym_meta := list [⟨1#u32,0#u32,0#u64,0#u64⟩] (by simp) }
  ⟨list [obj 0#u32, obj 1#u32] (by simp), list [none,none], ⟨false,false⟩⟩

private def frame : ShardOut (σ := Unit) :=
  { ShardListsCases.shard false [] [] (by simp) with
    errors := .from [⟨"old",.Other⟩] (by scalar_tac) }

private def job (x : Item Bool Unit Unit) : Job input Unit where
  T := Option (bald_resolve_types.Global (σ := Unit))
  R := alloc.vec.Vec ResolveError
  inst := { table with excludes := fun _ _ => ok x.2.1.1 }
  hears := observer input
  vector := id
  t := none
  sections := list []
  notes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩
  r := alloc.vec.Vec.new _
  frame := frame

private def items := work (.from [true,false] (by scalar_tac)) [(),()] [(),()]

private def sample (parallel : Bool) (warnings : Option Unit) (empty : Bool) :
    Option (List (List (String × Bool))) := do
  let f := fun x => (job x).call
  let rows ← if parallel then
      let par := bald_par.Par.mk (fun _ => .at 1 .whole .whole) id (fun _ => .alone)
      let v ← got (parallelCollect job items par)
      some v.val
    else got (bald_par.each f items.val)
  let suffix := fun l i j : Nat => if (l,i,j) = (7,1,0) then " at x" else "wrong slot"
  return (shard_out warnings empty 7 suffix rows).map fun s =>
    s.errors.val.map fun e => (e.message, isDuplicate e)

#guard sample false none false == some [[],[("duplicate symbol at x",true)]]
#guard sample true none false == some [[],[("duplicate symbol at x",true)]]
#guard sample true none true == some [[],[("duplicate symbol",true)]]
#guard sample true (some ()) false == some [[],[]]

/-- Neither a swap, a demotion, nor warning publication can witness the
strict kind equation for these unequal adjacent diagnostics. -/
theorem reject :
    let es : List ResolveError := [⟨"same",.Other⟩,⟨"same",.Duplicate⟩]
    let mixed := { frame with errors := alloc.vec.Vec.from es (by scalar_tac) }
    let result := fun w => (shard_out w false 0 (fun _ _ _ => " place") [frame,mixed]).map kinds
    result none = [[false],[false,true]] ∧
    result none ≠ [[false,true],[false]] ∧
    result none ≠ [[false],[true,false]] ∧
    result none ≠ [[false],[false,false]] ∧
    result (some ()) ≠ result none := by
  decide

#print axioms reject
end LinkReference.Equivalence.DriverProductionDuplicate.Drain.Controls
