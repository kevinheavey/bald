import DriverClashDispatch
import DriverIndexedClashControls

/-! Retain the two actual stamped symbol rows of the existing indexed
control. Drop the first job or move it behind the empty shards, keeping
the job and suffix calls unchanged. -/
open Aeneas Aeneas.Std Result SymbolStepCases
namespace LinkReference.Equivalence.DriverClashDispatch.Controls
open DriverIndexedClash DriverClashJoin DriverProductionDuplicate DriverClashesBridge
open DriverMergeErrorExtract

section
variable {ω : Type} [bald_resolve_walk.Foreign ω]
  {ns : Slice DriverBindRegions.Row} {t : DriverBindRegions.Trace (DriverIndexedClash.Cell ω)}

theorem omitted (part : Partition ns t) (size : ns.val.length = 16) (k : Nat) :
    ((items ns t).val.eraseIdx k).length = 16 ↔ 16 ≤ k := by
  rw [List.length_eraseIdx,length part,size]
  split <;> omega

theorem shifted (part : Partition ns t) {i j : Nat} (ne : i ≠ j) {q : Item ω}
    (at_ : (items ns t).val[i]? = some q) : (items ns t).val[j]? ≠ some q := by
  intro other
  exact ne ((atIndex part at_).1.symm.trans (atIndex part other).1)

end

open private LinkReference.Equivalence.DriverIndexedClash.Controls.setup
  LinkReference.Equivalence.DriverIndexedClash.Controls.twoKeys from DriverIndexedClashControls

private def sample (second : Std.U32) : Captures Unit Unit Unit :=
  let p := LinkReference.Equivalence.DriverIndexedClash.Controls.setup second
  let seed := p.frame (0,(((0#u32,0#u32,[]),[]),[]))
  ⟨p.inputs,p.storage,p.exclude,seed.receiver,seed.names,fun q => (p.frame q).rest⟩

private def run (second : Std.U32) (edit : Option (List (Item Unit) → List (Item Unit))) :
    Option (Nat × List (Nat × Bool × Bool)) := do
  let c := sample second
  let ns := LinkReference.Equivalence.DriverIndexedClash.Controls.twoKeys
  let t ← DriverBindRegions.resolveMid ns [] false
    (fun n => some (List.replicate n (none : DriverIndexedClash.Cell Unit)))
  let xs ← (match edit with
    | none => (DriverClashDispatch.collect c ns t).map
        (fun v : alloc.vec.Vec (bald_resolve_shard_state.ShardOut (σ := Unit)) => v.val)
    | some editJobs =>
      DriverBindNumbering.returned
        (bald_par.each (fun q => (job c ns q).call) (editJobs (items ns t).val)))
  let rows := Drain.shard_out none false 1 (fun _ i _ => if i = 0 then " right" else " shifted") xs
  let raw := xs.flatMap DriverFinishBridge.errors
  let expected := raw.map fun e : bald_resolve_shard_state.bald_args_diagnostics.ResolveError =>
    e.message ++ " right"
  let seen := rows.zipIdx.flatMap fun pair : bald_resolve_shard_state.ShardOut (σ := Unit) × Nat =>
    let (row,i) := pair
    (DriverFinishBridge.errors row).map fun e =>
      (i,isDuplicate e,expected == [e.message])
  return (xs.length,seen)

#guard run 0#u32 none == some (16,[(0,true,true)])
#guard run 0#u32 (some List.tail) == some (15,[])
#guard run 0#u32 (some fun xs => xs.drop 1 ++ xs.take 1) == some (16,[(15,true,false)])
#guard run 1#u32 none == some (16,[])

#print axioms omitted
#print axioms shifted
end LinkReference.Equivalence.DriverClashDispatch.Controls
