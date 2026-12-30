module
public import ParModel
@[expose] public section

/-! What few translations need of Rayon and `bald_par` beside `ParModel`: `flat_map_iter`, `fold`, a `join` that writes, the collection of a set
and a look into a cell.
`scripts/check-crates-aeneas.py` imports this module only into a translation that uses one of its names, so a change here
leaves the other entries alone. -/
open Aeneas Aeneas.Std Result bald_par
set_option linter.style.nameCheck false
set_option linter.dupNamespace false

structure rayon.iter.flat_map_iter.FlatMapIter (I F : Type) where
  base : I
  f : F

structure rayon.iter.fold.Fold (I ID F : Type) where
  base : I
  identity : ID
  f : F

def rayon.iter.ParallelIterator.flat_map_iter.default {Self F SI Iter Item T : Type} (_ : rayon.iter.ParallelIterator Self Item)
    (_ : core.ops.function.Fn F Item SI) (_ : core.iter.traits.collect.IntoIterator SI T Iter) (i : Self) (f : F) :
    Result (rayon.iter.flat_map_iter.FlatMapIter Self F) := ok ⟨i,f⟩

/-- One worker reads the iterator that `f` makes of an item. -/
def rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator {I F SI Iter Item T : Type}
    (inst : rayon.iter.ParallelIterator I Item) (fn : core.ops.function.Fn F Item SI) (into : core.iter.traits.collect.IntoIterator SI T Iter) :
    rayon.iter.ParallelIterator (rayon.iter.flat_map_iter.FlatMapIter I F) T where
  drive i := do
    let items ← inst.drive i.base
    items.mapRuns fun _ xs => do
      let all ← each (fun x => do
        let s ← fn.call i.f x
        let it ← into.into_iter s
        alloc.vec.FromIteratorVec.iterToList into.iteratorInst it []) xs
      ok all.flatten

def rayon.iter.ParallelIterator.fold.default {Self T ID F Item : Type} (_ : rayon.iter.ParallelIterator Self Item)
    (_ : core.ops.function.Fn F (T × Item) T) (_ : core.ops.function.Fn ID Unit T) (i : Self) (id : ID) (f : F) :
    Result (rayon.iter.fold.Fold Self ID F) := ok ⟨i,id,f⟩

/-- One value for each run, starting from `identity`. -/
def rayon.iter.fold.Fold.Insts.RayonIterParallelIterator {I ID F T Item : Type} (inst : rayon.iter.ParallelIterator I Item)
    (fn : core.ops.function.Fn F (T × Item) T) (identity : core.ops.function.Fn ID Unit T) :
    rayon.iter.ParallelIterator (rayon.iter.fold.Fold I ID F) T where
  drive i := do
    let items ← inst.drive i.base
    items.mapRuns fun _ xs => do
      let start ← identity.call i.identity ()
      let y ← xs.foldlM (fun a x => fn.call i.f (a,x)) start
      ok [y]

/-- The hash and its builder decide nothing that a proof sees. -/
def std.collections.hash.set.HashSetVSGlobal.Insts.RayonIterFromParallelIterator {V : Type} {Hash Build Default : Type _} (eq : core.cmp.Eq V)
    (_ : Hash) (_ : Build) (_ : Default) : rayon.iter.FromParallelIterator (std.collections.hash.set.HashSet V) V where
  from_items i := i.all.foldlM (fun s x => do let (_,s) ← s.insert eq x; ok s) ⟨[]⟩

/-- What the cell has now. -/
def bald_par.Once.get {T : Type} (cell : bald_par.Once T) : Result (Option T) := ok cell.value

def rayon.iter.len.MaxLen.Insts.RayonIterIndexedParallelIterator {I Item : Type} (inst : rayon.iter.IndexedParallelIterator I Item) :
    rayon.iter.IndexedParallelIterator (rayon.iter.len.MaxLen I) Item := ⟨rayon.iter.len.MaxLen.Insts.RayonIterParallelIterator inst⟩

/-- A type whose ranges are cut by places. -/
structure rayon.range.IndexedInteger (T : Type) where
  toInteger : rayon.range.Integer T

def Usize.Insts.RayonRangePrivateIndexedRangeInteger : rayon.range.IndexedInteger Std.Usize := ⟨Usize.Insts.RayonRangePrivateRangeInteger⟩

def rayon.range.Iter.Insts.RayonIterIndexedParallelIterator {T : Type} (inst : rayon.range.IndexedInteger T) :
    rayon.iter.IndexedParallelIterator (rayon.range.Iter T) T := ⟨rayon.range.Iter.Insts.RayonIterParallelIterator inst.toInteger⟩

/-- `join` whose second job writes through a `&mut` borrow that its closure captures. The job returns the closure with what it wrote. -/
def bald_par.Par.join.wrote {A F G : Type} (first : core.ops.function.FnOnce F Par A) (second : G → Par → Result G) (par : Par) (f : F) (g : G) :
    Result ((A × Unit) × G) := do
  let a ← first.call_once f (par.child 0)
  let g ← second g (par.child 1)
  ok ((a,()),g)
