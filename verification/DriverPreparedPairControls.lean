import DriverPreparedPair

/-! On the actual caller rows, reversing files preserves the section
total and a stale provider mask preserves its length. Neither is safe
to pass to the other arm of the join. -/
namespace LinkReference.Equivalence.DriverPreparedPair.Controls
open DriverPositiveExample
open DriverWinnerGate
open DriverComdatPrep (untouched kept)
open SystemExample (b)

private def slots := DriverTablesJoin.rows .caller (fun _ => 0) 0
private def hash (_ : String) : UInt64 := 0
private def live := kept (untouched 2).masks
private def stale := [none,some [false,true]]
private noncomputable def files := [PC.a.symbols,b.symbols]

theorem original :
    readRows hash live 0 files slots = some [start hash,useF hash,provider hash] ∧
    Exact (walkShard [start hash,useF hash,provider hash]) 0 0 := by
  refine ⟨rfl,?_⟩
  change Exact (walkShard (pairRows 0 0 hash 0)) 0 0
  rw [(shard 0 0 0 hash).1,(shard 0 0 0 hash).2]
  exact exactResult 0 0 hash

theorem reversed :
    let sizes := [PC.a.sections.size,b.sections.size]
    sizes.reverse.sum = sizes.sum ∧ sizes.reverse ≠ sizes ∧
      readRows hash live 0 files.reverse slots = none := by
  exact ⟨List.sum_reverse _,by decide,rfl⟩

theorem staleProvider :
    stale.length = (untouched 2).masks.length ∧
    stale ≠ (untouched 2).masks ∧
    readRows hash (kept stale) 0 files slots = none :=
  ⟨rfl,by decide,rfl⟩

theorem shortMask :
    kept [none] = live ∧ ([none] : List DriverComdatPrep.Mask) ≠ (untouched 2).masks :=
  ⟨(DriverComdatPrep.allKept 1).trans (DriverComdatPrep.allKept 2).symm,by decide⟩

#print axioms original
#print axioms reversed
#print axioms staleProvider
#print axioms shortMask
end LinkReference.Equivalence.DriverPreparedPair.Controls
