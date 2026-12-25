module
public import ParModel
@[expose] public section

/-! The sum of parallel items, in a module of its own since few entries need it. `check-crates-aeneas.py` imports it where a translation has one. -/
open Aeneas Aeneas.Std Result

/-- Rayon sums each run, and then the two sums wherever it had split the items. -/
def rayon.iter.ParallelIterator.sum.default {Self Item S : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (item : core.iter.traits.accum.Sum S Item) (part : core.iter.traits.accum.Sum S S) (i : Self) : Result S := do
  let items ← inst.drive i
  items.runs.join (fun xs => do let v ← bald_par.vec xs; item.sum (core.iter.traits.iterator.IteratorVecIntoIter Item) v)
    fun a b => do let v ← bald_par.vec [a,b]; part.sum (core.iter.traits.iterator.IteratorVecIntoIter S) v
