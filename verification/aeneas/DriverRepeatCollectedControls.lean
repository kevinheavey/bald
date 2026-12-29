import DriverRepeatCollectedNative
import SymbolStepCases
import ShardListsCases

/-! Exercise the translated walk with a stale frame and two reporter
entries. The middle job alone visits both definitions. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
namespace LinkReference.Equivalence.DriverRepeatCollected.Controls
open DriverProductionDuplicate

private def input : Inputs (σ := Unit) :=
  let obj := fun k =>
    { file k (symbol 0x10#u8) with gsym_meta := list [⟨1#u32,0#u32,0#u64,0#u64⟩] (by simp) }
  ⟨list [obj 0#u32,obj 1#u32] (by simp),list [none,none],⟨false,false⟩⟩

private def job (x : Item Bool Nat Nat) : Drain.Job input Unit where
  T := Option (bald_resolve_types.Global (σ := Unit))
  R := alloc.vec.Vec ResolveError
  inst := { table with excludes := fun _ _ => ok x.2.1.1 }
  hears := ⟨fun es _ _ _ _ => alloc.vec.Vec.push es ⟨"duplicate",.Duplicate⟩⟩
  vector := id
  t := none
  sections := list []
  notes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩
  r := if x.1 = 1 then .from [⟨s!"{x.2.1.2}/{x.2.2}",.Other⟩] (by scalar_tac)
       else alloc.vec.Vec.new _
  frame := { ShardListsCases.shard false [] [] (by simp) with
    errors := .from [⟨"stale",.Other⟩] (by scalar_tac) }

private def numbers : alloc.vec.Vec Bool := .from [true,false,true] (by scalar_tac)
private def regions := [2,3,4]
private def sections := [5,6,7]
private def config (empty : Bool) : DriverRepeatInstall.Drain :=
  ⟨empty,7,fun l i j => s!"@{l}.{i}.{j}"⟩

private def messages (xs : List Field) :=
  xs.map fun x => x.errors.map fun e => (e.message,isDuplicate ⟨e.message,e.kind⟩)

private def run (parallel empty : Bool) := do
  let items := Drain.work numbers regions sections
  let v ← if parallel then
      let cut := bald_par.Par.mk (fun _ => .at 1 .whole .whole) id (fun _ => .alone)
      got (Drain.parallelCollect job items cut)
    else do
      let xs ← got (bald_par.each (fun x => (job x).call) items.val)
      if h : xs.length ≤ Usize.max then some (.from xs h) else none
  return messages (drained (config empty) v)

private def expected := [[],[("3/6@7.1.0",false),("duplicate@7.1.1",true)],[]]

#guard run false false == some expected
#guard run true false == some expected
#guard run true true == some (messages (workers job numbers regions sections).rows)
#guard messages (workers job numbers regions sections).rows ==
  [[],[("3/6",false),("duplicate",true)],[]]
#guard messages (workers job numbers regions [5,6]).rows !=
  messages (workers job numbers regions sections).rows
#guard messages (workers job numbers [3,2,4] sections).rows !=
  messages (workers job numbers regions sections).rows

end LinkReference.Equivalence.DriverRepeatCollected.Controls
