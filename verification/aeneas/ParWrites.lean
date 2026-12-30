module
public import ParMore
@[expose] public section

/-! Parallel iterators over items with `&mut` borrows whose closures also return a value: `map` with `reduce`, and `filter` with `flat_map_iter` and `collect`.
`scripts/check-crates-aeneas.py` imports this module only into a translation that uses one of its names. -/
open Aeneas Aeneas.Std Result bald_par
set_option linter.style.nameCheck false
set_option linter.dupNamespace false

/-- What closures can write to in an item. -/
class bald_par.Part (Item Back : Type) where
  part : Item → Back

instance {X : Type} : Part X X := ⟨id⟩
instance (priority := 900) {A B X : Type} [inst : Part B X] : Part (A × B) X := ⟨fun x => inst.part x.2⟩
instance (priority := 800) {A B X : Type} [inst : Part A X] : Part (A × B) X := ⟨fun x => inst.part x.1⟩

/-! Only the second side of this zip lends its items. -/
instance (priority := 500) {A B Back : Type} [Lends B Back] :
    Adapts (A × B) (rayon.iter.zip.Zip A B) (rayon.iter.zip.Zip A B × (rayon.iter.zip.Zip A B → B)) := ⟨fun z => (z,(·.b))⟩
instance (priority := 500) {A B Back : Type} [inst : Lends B Back] : Lends (rayon.iter.zip.Zip A B) Back where
  put z out := do
    let b ← inst.put z.b out
    ok { z with b := b }

/-- An iterator whose closures write to the items: `drive` also returns it with what they left there. -/
structure bald_par.Storing (Self Item : Type) where
  drive : Self → Result (Items Item × Self)

/-- Run `f` on every item, and store what it leaves in them. -/
def bald_par.Storing.of {I Item R Back : Type} [lends : Lends I Back] (inst : rayon.iter.ParallelIterator I Item) (f : Item → Result (List R × Back)) (i : I) :
    Result (Items R × I) := do
  let items ← inst.drive i
  let done ← items.mapRuns fun _ => each f
  let out ← done.mapRuns fun _ xs => ok (xs.flatMap (·.1))
  let i ← lends.put i (done.all.map (·.2))
  ok (out,i)

def rayon.iter.ParallelIterator.map.wrote {Self F Item R Back : Type} (_ : rayon.iter.ParallelIterator Self Item) (_ : Writes F Item (R × Back)) (i : Self) (f : F) :
    Result (rayon.iter.map.Map Self F × (rayon.iter.map.Map Self F → Self)) := ok (⟨i,f⟩,(·.base))

def bald_par.Storing.map {I F Item R Back : Type} [Lends I Back] (inst : rayon.iter.ParallelIterator I Item) (fn : Writes F Item (R × Back)) :
    Storing (rayon.iter.map.Map I F) R where
  drive i := do
    let (out,base) ← Storing.of inst (fun x => do let (r,back) ← fn.call i.f x; ok ([r],back)) i.base
    ok (out,{ i with base := base })

/-- A filter over such items. Its closure only looks at them. -/
structure bald_par.Filtered (I P Item : Type) where
  inst : rayon.iter.ParallelIterator I Item
  keep : Writes P Item Bool

def rayon.iter.ParallelIterator.filter.wrote {Self P Item : Type} (_ : rayon.iter.ParallelIterator Self Item) (_ : Writes P Item Bool) (i : Self) (p : P) :
    Result (rayon.iter.filter.Filter Self P × (rayon.iter.filter.Filter Self P → Self)) := ok (⟨i,p⟩,(·.base))

def rayon.iter.ParallelIterator.flat_map_iter.wrote {I P F SI Iter Item T Back : Type} (_ : Filtered I P Item) (_ : Writes F Item (SI × Back))
    (_ : core.iter.traits.collect.IntoIterator SI T Iter) (i : rayon.iter.filter.Filter I P) (f : F) :
    Result (rayon.iter.flat_map_iter.FlatMapIter (rayon.iter.filter.Filter I P) F ×
      (rayon.iter.flat_map_iter.FlatMapIter (rayon.iter.filter.Filter I P) F → rayon.iter.filter.Filter I P)) := ok (⟨i,f⟩,(·.base))

/-- An item that the filter drops stays as it is. -/
def bald_par.Storing.flat {I P F SI Iter Item T Back : Type} [Lends I Back] [part : Part Item Back] (filtered : Filtered I P Item) (fn : Writes F Item (SI × Back))
    (into : core.iter.traits.collect.IntoIterator SI T Iter) : Storing (rayon.iter.flat_map_iter.FlatMapIter (rayon.iter.filter.Filter I P) F) T where
  drive i := do
    let (out,base) ← Storing.of filtered.inst (fun x => do
      let kept ← filtered.keep.call i.base.f x
      if kept then do
        let (s,back) ← fn.call i.f x
        let it ← into.into_iter s
        let all ← alloc.vec.FromIteratorVec.iterToList into.iteratorInst it []
        ok (all,back)
      else ok ([],part.part x)) i.base.base
    ok (out,{ i with base := { i.base with base := base } })

def rayon.iter.ParallelIterator.reduce.wrote {Self OP ID Item : Type} (storing : Storing Self Item) (op : core.ops.function.Fn OP (Item × Item) Item)
    (identity : core.ops.function.Fn ID Unit Item) (i : Self) (id : ID) (f : OP) : Result (Item × Self) := do
  let (items,i) ← storing.drive i
  let all ← items.runs.join (rayon.iter.ParallelIterator.fold op identity id f) fun a b => op.call f (a,b)
  ok (all,i)

def rayon.iter.ParallelIterator.collect.wrote {Self C Item : Type} (storing : Storing Self Item) (into : rayon.iter.FromParallelIterator C Item) (i : Self) :
    Result (C × Self) := do
  let (items,i) ← storing.drive i
  let all ← into.from_items items
  ok (all,i)

/-- What the cell has, once no thread can fill it any more. -/
def bald_par.RaceOnce.get {T : Type} (cell : bald_par.RaceOnce T) : Result (Option T) := ok cell.value
