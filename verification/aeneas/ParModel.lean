module
public import Aeneas
@[expose] public section

/-! What `bald-par` and Rayon compute, for `scripts/check-crates-aeneas.py`.

The script removes the declarations of `bald_par`, `rayon` and `rayon_core` from a
translation and imports this module, which defines those that proofs have needed
under the names that Aeneas gives them. A missing one is an error.

Rust runs a parallel operation in some way that depends on timing. Here a `Par`
stands for one such way: how the items are cut into runs, and which of several
candidates is seen first. A theorem about every `Par` holds however the work is
scheduled. `ParLaws` proves when an operation gives the sequential result.

A model may fail where Rust would return, and never the other way round: `any` runs
its closure on every item, while Rayon stops early. Stream 10 in
`clanker-docs/lean-linker-roadmap.md` lists what this module assumes of Rayon and
the compiler. -/
open Aeneas Aeneas.Std Result
set_option linter.style.nameCheck false
set_option linter.dupNamespace false

/-- How Rayon cuts a run of items in two, again and again. -/
inductive bald_par.Cut where
  | whole
  | at (n : Nat) (left right : bald_par.Cut)

/-- One way to run parallel work: the cuts for each number of items, the choice
among several candidates, and the ways to run the work nested in it. `alone` runs
everything on one worker. -/
inductive bald_par.Par where
  | alone
  | mk (cut : Nat → bald_par.Cut) (pick : Nat → Nat) (child : Nat → bald_par.Par)

namespace bald_par

instance : Inhabited Par := ⟨.alone⟩

def Par.cut : Par → Nat → Cut
  | .alone => fun _ => .whole
  | .mk cut _ _ => cut

def Par.pick : Par → Nat → Nat
  | .alone => fun _ => 0
  | .mk _ pick _ => pick

def Par.child : Par → Nat → Par
  | .alone => fun _ => .alone
  | .mk _ _ child => child

/-- Items as they are cut among workers, in order. -/
inductive Runs (α : Type) where
  | one (items : List α)
  | two (left right : Runs α)

def Runs.items {α : Type} : Runs α → List α
  | .one xs => xs
  | .two l r => l.items ++ r.items

def Cut.runs {α : Type} : Cut → List α → Runs α
  | .whole, xs => .one xs
  | .at n l r, xs => .two (l.runs (xs.take n)) (r.runs (xs.drop n))

/-- Replace the items of each run, in order: `f` gets a run and the number of items before it. -/
def Runs.mapRuns {α β : Type} (f : Nat → List α → Result (List β)) : Nat → Runs α → Result (Runs β)
  | n, .one xs => do
    let ys ← f n xs
    ok (.one ys)
  | n, .two l r => do
    let l' ← l.mapRuns f n
    let r' ← r.mapRuns f (n + l.items.length)
    ok (.two l' r')

/-- One value from each run, joined in pairs. -/
def Runs.join {α β : Type} (leaf : List α → Result β) (op : β → β → Result β) : Runs α → Result β
  | .one xs => leaf xs
  | .two l r => do
    let a ← l.join leaf op
    let b ← r.join leaf op
    op a b

/-- What a parallel iterator produces, and the `Par` that it came from. -/
structure Items (α : Type) where
  par : Par
  runs : Runs α

def Items.all {α : Type} (i : Items α) : List α := i.runs.items

def Items.of {α : Type} (par : Par) (xs : List α) : Items α := ⟨par,(par.cut xs.length).runs xs⟩

def Items.mapRuns {α β : Type} (f : Nat → List α → Result (List β)) (i : Items α) : Result (Items β) := do
  let runs ← i.runs.mapRuns f 0
  ok ⟨i.par,runs⟩

/-- `f` on every item, in order. `List.mapM` at this type, by plain recursion. -/
def each {α β : Type} (f : α → Result β) : List α → Result (List β)
  | [] => ok []
  | x :: xs => do
    let y ← f x
    let ys ← each f xs
    ok (y :: ys)

/-- A vector of these items. Rust aborts if memory runs out. -/
def vec {α : Type} (xs : List α) : Result (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then ok (.from xs h) else fail .panic

def index (n : Nat) : Result Std.Usize :=
  if h : n ≤ Usize.max then ok (Usize.ofNatCore n (by scalar_tac)) else fail .panic

/-- The pieces of a slice, `n` items each but for the last. -/
def pieces {α : Type} (n : Nat) (s : Slice α) : List (Slice α) :=
  (List.range ((s.val.length + n - 1) / n)).map fun i =>
    .from ((s.val.drop (i*n)).take n) (by
      have := s.property
      simp only [List.length_take,List.length_drop]
      omega)

/-- Windows of `n` neighbours. -/
def windowsOf {α : Type} (n : Nat) (s : Slice α) : List (Slice α) :=
  (List.range (s.val.length + 1 - n)).map fun i =>
    .from ((s.val.drop i).take n) (by
      have := s.property
      simp only [List.length_take,List.length_drop]
      omega)

def settledRun {α : Type} (_ : α → Prop) : Result α := fail .undef

/-- What threads leave in memory that they share, while each writes its own places: any value that fits what
every thread did. Nothing can run this. -/
@[implemented_by settledRun]
def settled {α : Type} (Fits : α → Prop) : Result α :=
  open Classical in if h : ∃ a, Fits a then ok h.choose else fail .undef

/-- A value behind a lock. No operation on it has a model yet. -/
structure Mutex (α : Type) where
  value : α

end bald_par
open bald_par

/-! ## Traits -/

structure rayon.iter.ParallelIterator (Self Item : Type) where
  drive : Self → Result (Items Item)

structure rayon.iter.IndexedParallelIterator (Self Item : Type) where
  ParallelIteratorInst : rayon.iter.ParallelIterator Self Item

structure rayon.iter.IntoParallelIterator (Self Iter Item : Type) where
  ParallelIteratorInst : rayon.iter.ParallelIterator Iter Item
  into_par_iter : Par → Self → Result Iter

structure rayon.iter.IntoParallelRefIterator (Self Iter Item : Type) where
  ParallelIteratorInst : rayon.iter.ParallelIterator Iter Item
  par_iter : Par → Self → Result Iter

structure rayon.iter.IntoParallelRefMutIterator (Self Iter Item : Type) where
  ParallelIteratorInst : rayon.iter.ParallelIterator Iter Item
  par_iter_mut : Par → Self → Result Iter

structure rayon.iter.FromParallelIterator (Self Item : Type) where
  from_items : Items Item → Result Self

structure rayon.iter.ParallelExtend (Self Item : Type) where
  extend_items : Self → Items Item → Result Self

/-- An iterator that is already parallel keeps its `Par`. -/
def rayon.iter.IntoParallelIterator.Blanket {Self Item : Type} (inst : rayon.iter.ParallelIterator Self Item) :
    rayon.iter.IntoParallelIterator Self Self Item where
  ParallelIteratorInst := inst
  into_par_iter _ x := ok x

def rayon.iter.IntoParallelRefMutIterator.Blanket {Self Iter Item : Type}
    (inst : rayon.iter.IntoParallelIterator Self Iter Item) : rayon.iter.IntoParallelRefMutIterator Self Iter Item where
  ParallelIteratorInst := inst.ParallelIteratorInst
  par_iter_mut := inst.into_par_iter

def rayon.iter.IntoParallelRefIterator.Blanket {Self Iter Item : Type}
    (inst : rayon.iter.IntoParallelIterator Self Iter Item) : rayon.iter.IntoParallelRefIterator Self Iter Item where
  ParallelIteratorInst := inst.ParallelIteratorInst
  par_iter := inst.into_par_iter

/-! ## Closures that write

A closure that gets `&mut` borrows returns what it leaves in them. Its instance of `Fn`
would drop that, so the script makes it one of these. Workers get disjoint items, so
each result goes back to its own place whatever the order. -/

structure bald_par.Writes (F Item Back : Type) where
  call : F → Item → Result Back

/-- An iterator over `&mut` items: `put` stores what the closures left in them. -/
class bald_par.Lends (Self : Type) (Back : outParam Type) where
  put : Self → List Back → Result Self

/-! ## Sources -/

structure rayon.slice.Iter (T : Type) where
  par : Par
  slice : Slice T

structure rayon.slice.IterMut (T : Type) where
  par : Par
  slice : Slice T

structure rayon.slice.chunks.Chunks (T : Type) where
  par : Par
  slice : Slice T
  size : Std.Usize

structure rayon.slice.chunks.ChunksMut (T : Type) where
  par : Par
  slice : Slice T
  size : Std.Usize

structure rayon.slice.windows.Windows (T : Type) where
  par : Par
  slice : Slice T
  size : Std.Usize

structure rayon.vec.IntoIter (T : Type) where
  par : Par
  vec : alloc.vec.Vec T

structure rayon.range.Iter (T : Type) where
  par : Par
  range : core.ops.range.Range T

def rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT (T : Type) :
    rayon.iter.ParallelIterator (rayon.slice.Iter T) T where
  drive i := ok (.of i.par i.slice.val)

def rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (T : Type) :
    rayon.iter.IndexedParallelIterator (rayon.slice.Iter T) T :=
  ⟨rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT T⟩

def rayon.slice.IterMut.Insts.RayonIterParallelIteratorMutDataT (T : Type) :
    rayon.iter.ParallelIterator (rayon.slice.IterMut T) T where
  drive i := ok (.of i.par i.slice.val)

def rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT (T : Type) :
    rayon.iter.IndexedParallelIterator (rayon.slice.IterMut T) T :=
  ⟨rayon.slice.IterMut.Insts.RayonIterParallelIteratorMutDataT T⟩

def rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice (T : Type) :
    rayon.iter.ParallelIterator (rayon.slice.chunks.Chunks T) (Slice T) where
  drive i := ok (.of i.par (pieces i.size.val i.slice))

def rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (T : Type) :
    rayon.iter.IndexedParallelIterator (rayon.slice.chunks.Chunks T) (Slice T) :=
  ⟨rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice T⟩

def rayon.slice.chunks.ChunksMut.Insts.RayonIterParallelIteratorMutDataSlice (T : Type) :
    rayon.iter.ParallelIterator (rayon.slice.chunks.ChunksMut T) (Slice T) where
  drive i := ok (.of i.par (pieces i.size.val i.slice))

def rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice (T : Type) :
    rayon.iter.IndexedParallelIterator (rayon.slice.chunks.ChunksMut T) (Slice T) :=
  ⟨rayon.slice.chunks.ChunksMut.Insts.RayonIterParallelIteratorMutDataSlice T⟩

def rayon.slice.windows.Windows.Insts.RayonIterParallelIteratorSharedDataSlice (T : Type) :
    rayon.iter.ParallelIterator (rayon.slice.windows.Windows T) (Slice T) where
  drive i := ok (.of i.par (windowsOf i.size.val i.slice))

def rayon.slice.windows.Windows.Insts.RayonIterIndexedParallelIteratorSharedSlice (T : Type) :
    rayon.iter.IndexedParallelIterator (rayon.slice.windows.Windows T) (Slice T) where
  ParallelIteratorInst := rayon.slice.windows.Windows.Insts.RayonIterParallelIteratorSharedDataSlice T

def rayon.vec.IntoIter.Insts.RayonIterParallelIterator (T : Type) :
    rayon.iter.ParallelIterator (rayon.vec.IntoIter T) T where
  drive i := ok (.of i.par i.vec.val)

def rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator (T : Type) :
    rayon.iter.IndexedParallelIterator (rayon.vec.IntoIter T) T :=
  ⟨rayon.vec.IntoIter.Insts.RayonIterParallelIterator T⟩

/-- The numbers of a range of `usize`. -/
def rayon.range.IterUsize.items (r : core.ops.range.Range Std.Usize) : List Std.Usize :=
  List.ofFn fun i : Fin (r.«end».val - r.start.val) => Usize.ofNatCore (r.start.val + i.val) (by scalar_tac)

def rayon.range.IterUsize.Insts.RayonIterParallelIteratorUsize :
    rayon.iter.ParallelIterator (rayon.range.Iter Std.Usize) Std.Usize where
  drive i := ok (.of i.par (rayon.range.IterUsize.items i.range))

def rayon.range.IterUsize.Insts.RayonIterIndexedParallelIteratorUsize :
    rayon.iter.IndexedParallelIterator (rayon.range.Iter Std.Usize) Std.Usize :=
  ⟨rayon.range.IterUsize.Insts.RayonIterParallelIteratorUsize⟩

/-- The integer types whose ranges run in parallel. Some translations name the type apart from the range. -/
structure rayon.range.Integer (T : Type) where
  items : core.ops.range.Range T → List T

def Usize.Insts.RayonRangePrivateRangeInteger : rayon.range.Integer Std.Usize := ⟨rayon.range.IterUsize.items⟩

def rayon.range.Iter.Insts.RayonIterParallelIterator {T : Type} (inst : rayon.range.Integer T) :
    rayon.iter.ParallelIterator (rayon.range.Iter T) T where
  drive i := ok (.of i.par (inst.items i.range))

def core.ops.range.Range.Insts.RayonIterIntoParallelIteratorIterClause0_Item {T : Type}
    (inst : rayon.iter.ParallelIterator (rayon.range.Iter T) T) :
    rayon.iter.IntoParallelIterator (core.ops.range.Range T) (rayon.range.Iter T) T where
  ParallelIteratorInst := inst
  into_par_iter par r := ok ⟨par,r⟩

def SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT (T : Type) :
    rayon.iter.IntoParallelIterator (Slice T) (rayon.slice.Iter T) T where
  ParallelIteratorInst := rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT T
  into_par_iter par s := ok ⟨par,s⟩

def MutDataSlice.Insts.RayonIterIntoParallelIteratorIterMutMutDataT (T : Type) :
    rayon.iter.IntoParallelIterator (Slice T) (rayon.slice.IterMut T) T where
  ParallelIteratorInst := rayon.slice.IterMut.Insts.RayonIterParallelIteratorMutDataT T
  into_par_iter par s := ok ⟨par,s⟩

def SharedDataVec.Insts.RayonIterIntoParallelIteratorIterSharedDataT (T : Type) :
    rayon.iter.IntoParallelIterator (alloc.vec.Vec T) (rayon.slice.Iter T) T where
  ParallelIteratorInst := rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT T
  into_par_iter par v := ok ⟨par,v.slice⟩

def alloc.vec.Vec.Insts.RayonIterIntoParallelIterator (T : Type) :
    rayon.iter.IntoParallelIterator (alloc.vec.Vec T) (rayon.vec.IntoIter T) T where
  ParallelIteratorInst := rayon.vec.IntoIter.Insts.RayonIterParallelIterator T
  into_par_iter par v := ok ⟨par,v⟩

/-- Aeneas uses this name where it also translates another instance for vectors. -/
abbrev alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT := alloc.vec.Vec.Insts.RayonIterIntoParallelIterator

namespace bald_par

def Par.iter {T Iter Item : Type} (inst : rayon.iter.IntoParallelRefIterator T Iter Item) (par : Par) (x : T) :
    Result Iter := inst.par_iter par x

/-- What an iterator over `&mut` items has left in the value that it is over. -/
class Gives_back (Iter : Type) (T : outParam Type) where
  back : Iter → T

instance (T : Type) : Gives_back (rayon.slice.IterMut T) (Slice T) := ⟨rayon.slice.IterMut.slice⟩

def Par.iter_mut {T Iter Item : Type} [last : Gives_back Iter T] (inst : rayon.iter.IntoParallelRefMutIterator T Iter Item) (par : Par) (x : T) :
    Result (Iter × (Iter → T)) := do
  let i ← inst.par_iter_mut par x
  ok (i,last.back)

def Par.into_iter {T Iter Item : Type} (inst : rayon.iter.IntoParallelIterator T Iter Item) (par : Par) (x : T) :
    Result Iter := inst.into_par_iter par x

/-- The same for items with `&mut` borrows inside, and the vector that they come back in. -/
def Par.into_iter.lent {T : Type} (_ : rayon.iter.IntoParallelIterator (alloc.vec.Vec T) (rayon.vec.IntoIter T) T) (par : Par)
    (v : alloc.vec.Vec T) : Result (rayon.vec.IntoIter T × (rayon.vec.IntoIter T → alloc.vec.Vec T)) := ok (⟨par,v⟩,(·.vec))

/-- A `map` over items with borrows inside. -/
structure Lent (Self F Item R : Type) where
  inst : rayon.iter.ParallelIterator Self Item
  fn : Writes F Item (R × Item)

/-- Rayon refuses pieces of no size. -/
def Par.chunks {T : Type} (par : Par) (s : Slice T) (size : Std.Usize) : Result (rayon.slice.chunks.Chunks T) :=
  if size.val = 0 then fail .panic else ok ⟨par,s,size⟩

@[inherit_doc Par.chunks]
def Par.chunks_mut {T : Type} (par : Par) (s : Slice T) (size : Std.Usize) :
    Result (rayon.slice.chunks.ChunksMut T × (rayon.slice.chunks.ChunksMut T → Slice T)) :=
  if size.val = 0 then fail .panic else ok (⟨par,s,size⟩,rayon.slice.chunks.ChunksMut.slice)

@[inherit_doc Par.chunks]
def Par.windows {T : Type} (par : Par) (s : Slice T) (size : Std.Usize) : Result (rayon.slice.windows.Windows T) :=
  if size.val = 0 then fail .panic else ok ⟨par,s,size⟩

instance (T : Type) : Lends (rayon.slice.IterMut T) T where
  put i out := if h : out.length = i.slice.val.length then
      ok { i with slice := .from out (h ▸ i.slice.property) } else fail .panic

/-- For items with borrows inside only, so not an instance. -/
@[reducible] def lendsVec (T : Type) : Lends (rayon.vec.IntoIter T) T where
  put i out := if h : out.length = i.vec.val.length then
      ok { i with vec := .from out (h ▸ i.vec.property) } else fail .panic

/-- A piece has as many items after a closure as before. -/
instance (T : Type) : Lends (rayon.slice.chunks.ChunksMut T) (Slice T) where
  put i out := if h : out.map (·.val.length) = (pieces i.size.val i.slice).map (·.val.length) ∧
        (out.map (·.val)).flatten.length = i.slice.val.length then
      ok { i with slice := .from (out.map (·.val)).flatten (h.2 ▸ i.slice.property) } else fail .panic

end bald_par

/-! ## Adapters -/

structure rayon.iter.map.Map (I F : Type) where
  base : I
  f : F

structure rayon.iter.copied.Copied (I : Type) where
  base : I

structure rayon.iter.chain.Chain (A B : Type) where
  a : A
  b : B

structure rayon.iter.filter.Filter (I F : Type) where
  base : I
  f : F

structure rayon.iter.filter_map.FilterMap (I F : Type) where
  base : I
  f : F

structure rayon.iter.enumerate.Enumerate (I : Type) where
  base : I

structure rayon.iter.zip.Zip (A B : Type) where
  a : A
  b : B

structure rayon.iter.len.MinLen (I : Type) where
  base : I

structure rayon.iter.len.MaxLen (I : Type) where
  base : I

def rayon.iter.ParallelIterator.map.default {Self F R Item : Type} (_ : rayon.iter.ParallelIterator Self Item)
    (_ : core.ops.function.Fn F Item R) (i : Self) (f : F) : Result (rayon.iter.map.Map Self F) := ok ⟨i,f⟩

/-- `f` on every item, in order, with the number of items before each. -/
def bald_par.eachAt {α β : Type} (f : Nat → α → Result β) : Nat → List α → Result (List β)
  | _, [] => ok []
  | n, x :: xs => do
    let y ← f n x
    let ys ← bald_par.eachAt f (n+1) xs
    ok (y :: ys)

/-- What `map` runs on each run of items: a closure on every item, or for `map_par` one that also gets a `Par`. -/
class bald_par.Maps (Closure : Type) (F Item R : outParam Type) where
  run : Closure → F → bald_par.Par → Nat → List Item → Result (List R)

instance {F Item R : Type} : bald_par.Maps (core.ops.function.Fn F Item R) F Item R where
  run fn f _ _ := bald_par.each (fn.call f)

@[simp] theorem bald_par.maps_each {F Item R : Type} (fn : core.ops.function.Fn F Item R) (f : F) (par : bald_par.Par) :
    bald_par.Maps.run fn f par = fun _ => bald_par.each (fn.call f) := rfl

/-- The closure that `map_par` gives to `map`. -/
structure bald_par.Nested (F Item R : Type) where
  fn : core.ops.function.Fn F (bald_par.Par × Item) R

/-- Each item has its own way to run the work nested in its call. -/
instance {F Item R : Type} : bald_par.Maps (bald_par.Nested F Item R) F Item R where
  run fn f par := bald_par.eachAt fun k x => fn.fn.call f (par.child k,x)

def rayon.iter.map.Map.Insts.RayonIterParallelIterator {Closure I F R Item : Type} [maps : bald_par.Maps Closure F Item R]
    (inst : rayon.iter.ParallelIterator I Item) (fn : Closure) : rayon.iter.ParallelIterator (rayon.iter.map.Map I F) R where
  drive i := do
    let items ← inst.drive i.base
    items.mapRuns (maps.run fn i.f items.par)

def rayon.iter.map.Map.Insts.RayonIterIndexedParallelIterator {Closure I F R Item : Type} [maps : bald_par.Maps Closure F Item R]
    (inst : rayon.iter.IndexedParallelIterator I Item) (fn : Closure) :
    rayon.iter.IndexedParallelIterator (rayon.iter.map.Map I F) R :=
  ⟨rayon.iter.map.Map.Insts.RayonIterParallelIterator inst.ParallelIteratorInst fn⟩

structure bald_par.ParIteratorExt (Self Item : Type) where
  ParallelIteratorInst : rayon.iter.ParallelIterator Self Item

def bald_par.ParIteratorExt.Blanket {Self Item : Type} (inst : rayon.iter.ParallelIterator Self Item) :
    bald_par.ParIteratorExt Self Item := ⟨inst⟩

def bald_par.ParIteratorExt.map_par.closure.Insts.CoreOpsFunctionFnTupleClause0_Clause0_ItemR {F Item R : Type} (_ : Type)
    (fn : core.ops.function.Fn F (bald_par.Par × Item) R) : bald_par.Nested F Item R := ⟨fn⟩

def bald_par.ParIteratorExt.map_par.default {Self F R Item : Type} (_ : bald_par.ParIteratorExt Self Item)
    (_ : core.ops.function.Fn F (bald_par.Par × Item) R) (i : Self) (f : F) : Result (rayon.iter.map.Map Self F) := ok ⟨i,f⟩

/-- An item and its copy are one value here. -/
def rayon.iter.ParallelIterator.copied.default {Self T Item : Type} (_ : rayon.iter.ParallelIterator Self T) (_ : core.marker.Copy T)
    (_ : rayon.iter.ParallelIterator Self Item) (i : Self) : Result (rayon.iter.copied.Copied Self) := ok ⟨i⟩

def rayon.iter.copied.Copied.Insts.RayonIterParallelIterator {T I : Type} (inst : rayon.iter.ParallelIterator I T)
    (_ : core.marker.Copy T) : rayon.iter.ParallelIterator (rayon.iter.copied.Copied I) T where
  drive i := inst.drive i.base

def rayon.iter.copied.Copied.Insts.RayonIterIndexedParallelIterator {T I : Type} (inst : rayon.iter.IndexedParallelIterator I T)
    (copy : core.marker.Copy T) : rayon.iter.IndexedParallelIterator (rayon.iter.copied.Copied I) T :=
  ⟨rayon.iter.copied.Copied.Insts.RayonIterParallelIterator inst.ParallelIteratorInst copy⟩

/-- The items of one iterator and then those of the other. -/
def rayon.iter.chain.Chain.Insts.RayonIterParallelIterator {A B Item : Type} (left : rayon.iter.ParallelIterator A Item)
    (right : rayon.iter.ParallelIterator B Item) : rayon.iter.ParallelIterator (rayon.iter.chain.Chain A B) Item where
  drive i := do
    let a ← left.drive i.a
    let b ← right.drive i.b
    ok ⟨a.par,.two a.runs b.runs⟩

def rayon.iter.chain.Chain.Insts.RayonIterIndexedParallelIterator {A B Item : Type} (left : rayon.iter.IndexedParallelIterator A Item)
    (right : rayon.iter.IndexedParallelIterator B Item) : rayon.iter.IndexedParallelIterator (rayon.iter.chain.Chain A B) Item :=
  ⟨rayon.iter.chain.Chain.Insts.RayonIterParallelIterator left.ParallelIteratorInst right.ParallelIteratorInst⟩

def rayon.iter.ParallelIterator.chain.default {Self C Item Iter : Type} (left : rayon.iter.ParallelIterator Self Item)
    (into : rayon.iter.IntoParallelIterator C Iter Item) (a : Self) (c : C) : Result (rayon.iter.chain.Chain Self Iter) := do
  -- The right side takes the `Par` of the left one if it has none.
  let items ← left.drive a
  let b ← into.into_par_iter items.par c
  ok ⟨a,b⟩

def rayon.iter.ParallelIterator.filter.default {Self F Item : Type} (_ : rayon.iter.ParallelIterator Self Item)
    (_ : core.ops.function.Fn F Item Bool) (i : Self) (f : F) : Result (rayon.iter.filter.Filter Self F) := ok ⟨i,f⟩

/-- The items that `f` keeps. -/
def bald_par.kept {α β : Type} (f : α → Result (Option β)) (xs : List α) : Result (List β) := do
  let ys ← each f xs
  ok (ys.filterMap id)

@[inherit_doc bald_par.kept]
def bald_par.chosen {α : Type} (f : α → Result Bool) : List α → Result (List α) :=
  kept fun x => do
    let keep ← f x
    ok (if keep then some x else none)

def rayon.iter.filter.Filter.Insts.RayonIterParallelIterator {I F Item : Type}
    (inst : rayon.iter.ParallelIterator I Item) (fn : core.ops.function.Fn F Item Bool) :
    rayon.iter.ParallelIterator (rayon.iter.filter.Filter I F) Item where
  drive i := do
    let items ← inst.drive i.base
    items.mapRuns fun _ => chosen (fn.call i.f)

def rayon.iter.ParallelIterator.filter_map.default {Self F R Item : Type} (_ : rayon.iter.ParallelIterator Self Item)
    (_ : core.ops.function.Fn F Item (Option R)) (i : Self) (f : F) :
    Result (rayon.iter.filter_map.FilterMap Self F) := ok ⟨i,f⟩

def rayon.iter.filter_map.FilterMap.Insts.RayonIterParallelIterator {I F R Item : Type}
    (inst : rayon.iter.ParallelIterator I Item) (fn : core.ops.function.Fn F Item (Option R)) :
    rayon.iter.ParallelIterator (rayon.iter.filter_map.FilterMap I F) R where
  drive i := do
    let items ← inst.drive i.base
    items.mapRuns fun _ => kept (fn.call i.f)

/-- Pair items with their positions. -/
def bald_par.numbered {α : Type} : Nat → List α → Result (List (Std.Usize × α))
  | _, [] => ok []
  | n, x :: xs => do
    let i ← index n
    let rest ← numbered (n + 1) xs
    ok ((i,x) :: rest)

def rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item {I Item : Type}
    (inst : rayon.iter.IndexedParallelIterator I Item) :
    rayon.iter.ParallelIterator (rayon.iter.enumerate.Enumerate I) (Std.Usize × Item) where
  drive i := do
    let items ← inst.ParallelIteratorInst.drive i.base
    items.mapRuns numbered

def rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
    {I Item : Type} (inst : rayon.iter.IndexedParallelIterator I Item) :
    rayon.iter.IndexedParallelIterator (rayon.iter.enumerate.Enumerate I) (Std.Usize × Item) :=
  ⟨rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item inst⟩

/-- Rayon cuts both sides of a zip at the same places. -/
def rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair {A B X Y : Type}
    (left : rayon.iter.IndexedParallelIterator A X) (right : rayon.iter.IndexedParallelIterator B Y) :
    rayon.iter.ParallelIterator (rayon.iter.zip.Zip A B) (X × Y) where
  drive i := do
    let a ← left.ParallelIteratorInst.drive i.a
    let b ← right.ParallelIteratorInst.drive i.b
    ok (.of a.par (a.all.zip b.all))

def rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair {A B X Y : Type}
    (left : rayon.iter.IndexedParallelIterator A X) (right : rayon.iter.IndexedParallelIterator B Y) :
    rayon.iter.IndexedParallelIterator (rayon.iter.zip.Zip A B) (X × Y) :=
  ⟨rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair left right⟩

def rayon.iter.len.MinLen.Insts.RayonIterParallelIterator {I Item : Type}
    (inst : rayon.iter.IndexedParallelIterator I Item) :
    rayon.iter.ParallelIterator (rayon.iter.len.MinLen I) Item where
  drive i := inst.ParallelIteratorInst.drive i.base

def rayon.iter.len.MinLen.Insts.RayonIterIndexedParallelIterator {I Item : Type}
    (inst : rayon.iter.IndexedParallelIterator I Item) :
    rayon.iter.IndexedParallelIterator (rayon.iter.len.MinLen I) Item :=
  ⟨rayon.iter.len.MinLen.Insts.RayonIterParallelIterator inst⟩

def rayon.iter.len.MaxLen.Insts.RayonIterParallelIterator {I Item : Type}
    (inst : rayon.iter.IndexedParallelIterator I Item) :
    rayon.iter.ParallelIterator (rayon.iter.len.MaxLen I) Item where
  drive i := inst.ParallelIteratorInst.drive i.base

/-- An adapter over `&mut` items comes with a function that returns the borrows. -/
class bald_par.Adapts (Base Adapted : Type) (Out : outParam Type) where
  adapted : Adapted → Out

instance (priority := low) {Base Adapted : Type} : Adapts Base Adapted Adapted := ⟨id⟩
instance {A B Back : Type} [Lends A Back] :
    Adapts (A × B) (rayon.iter.zip.Zip A B) (rayon.iter.zip.Zip A B × (rayon.iter.zip.Zip A B → A)) := ⟨fun z => (z,(·.a))⟩
instance {I Back : Type} [Lends I Back] :
    Adapts I (rayon.iter.enumerate.Enumerate I) (rayon.iter.enumerate.Enumerate I × (rayon.iter.enumerate.Enumerate I → I)) :=
  ⟨fun e => (e,(·.base))⟩

instance {I Back : Type} [Lends I Back] :
    Adapts I (rayon.iter.len.MinLen I) (rayon.iter.len.MinLen I × (rayon.iter.len.MinLen I → I)) := ⟨fun e => (e,(·.base))⟩
instance {I Back : Type} [Lends I Back] :
    Adapts I (rayon.iter.len.MaxLen I) (rayon.iter.len.MaxLen I × (rayon.iter.len.MaxLen I → I)) := ⟨fun e => (e,(·.base))⟩

instance {I Back : Type} [inst : Lends I Back] : Lends (rayon.iter.len.MinLen I) Back where
  put e out := do
    let base ← inst.put e.base out
    ok { e with base := base }

instance {I Back : Type} [inst : Lends I Back] : Lends (rayon.iter.len.MaxLen I) Back where
  put e out := do
    let base ← inst.put e.base out
    ok { e with base := base }

instance {A B Back : Type} [inst : Lends A Back] : Lends (rayon.iter.zip.Zip A B) Back where
  put z out := do
    let a ← inst.put z.a out
    ok { z with a := a }

instance {I Back : Type} [inst : Lends I Back] : Lends (rayon.iter.enumerate.Enumerate I) Back where
  put e out := do
    let base ← inst.put e.base out
    ok { e with base := base }

/-! An iterator over two or three kinds of `&mut` items. Aeneas has a function for each lifetime that returns its borrow, and
gives each a copy of the iterator. All copies are the same, and hold what the closures left in the items of every kind. -/

class bald_par.LendsTwo (Self : Type) (X Y : outParam Type) where
  put : Self → List (X × Y) → Result Self

class bald_par.LendsThree (Self : Type) (X Y W : outParam Type) where
  put : Self → List (X × Y × W) → Result Self

instance {A B X Y : Type} [left : Lends A X] [right : Lends B Y] : LendsTwo (rayon.iter.zip.Zip A B) X Y where
  put z out := do
    let a ← left.put z.a (out.map (·.1))
    let b ← right.put z.b (out.map (·.2))
    ok ⟨a,b⟩

instance {A B X Y W : Type} [left : LendsTwo A X Y] [right : Lends B W] : LendsThree (rayon.iter.zip.Zip A B) X Y W where
  put z out := do
    let a ← left.put z.a (out.map fun o => (o.1,o.2.1))
    let b ← right.put z.b (out.map (·.2.2))
    ok ⟨a,b⟩

instance {I X Y : Type} [inst : LendsTwo I X Y] : LendsTwo (rayon.iter.enumerate.Enumerate I) X Y where
  put e out := do
    let base ← inst.put e.base out
    ok { e with base := base }

instance {I X Y W : Type} [inst : LendsThree I X Y W] : LendsThree (rayon.iter.enumerate.Enumerate I) X Y W where
  put e out := do
    let base ← inst.put e.base out
    ok { e with base := base }

instance (priority := high) {A B X Y : Type} [Lends A X] [Lends B Y] :
    Adapts (A × B) (rayon.iter.zip.Zip A B)
      (rayon.iter.zip.Zip A B × (rayon.iter.zip.Zip A B → A) × (rayon.iter.zip.Zip A B → B)) := ⟨fun z => (z,(·.a),(·.b))⟩
instance (priority := high+1) {A B X Y W : Type} [LendsTwo A X Y] [Lends B W] :
    Adapts (A × B) (rayon.iter.zip.Zip A B)
      (rayon.iter.zip.Zip A B × (rayon.iter.zip.Zip A B → A) × (rayon.iter.zip.Zip A B → A) × (rayon.iter.zip.Zip A B → B)) :=
  ⟨fun z => (z,(·.a),(·.a),(·.b))⟩
instance (priority := high) {I X Y : Type} [LendsTwo I X Y] :
    Adapts I (rayon.iter.enumerate.Enumerate I) (rayon.iter.enumerate.Enumerate I ×
      (rayon.iter.enumerate.Enumerate I → I) × (rayon.iter.enumerate.Enumerate I → I)) := ⟨fun e => (e,(·.base),(·.base))⟩
instance (priority := high+1) {I X Y W : Type} [LendsThree I X Y W] :
    Adapts I (rayon.iter.enumerate.Enumerate I) (rayon.iter.enumerate.Enumerate I ×
      (rayon.iter.enumerate.Enumerate I → I) × (rayon.iter.enumerate.Enumerate I → I) × (rayon.iter.enumerate.Enumerate I → I)) :=
  ⟨fun e => (e,(·.base),(·.base),(·.base))⟩

def rayon.iter.IndexedParallelIterator.zip.default {Self Z Iter X Y Out : Type}
    [out : Adapts (Self × Iter) (rayon.iter.zip.Zip Self Iter) Out]
    (left : rayon.iter.IndexedParallelIterator Self X) (into : rayon.iter.IntoParallelIterator Z Iter Y)
    (_ : rayon.iter.IndexedParallelIterator Iter Y) (a : Self) (z : Z) : Result Out := do
  -- The right side takes the `Par` of the left one if it has none.
  let items ← left.ParallelIteratorInst.drive a
  let b ← into.into_par_iter items.par z
  ok (out.adapted ⟨a,b⟩)

def rayon.iter.IndexedParallelIterator.enumerate.default {Self Item Out : Type}
    [out : Adapts Self (rayon.iter.enumerate.Enumerate Self) Out]
    (_ : rayon.iter.IndexedParallelIterator Self Item) (i : Self) : Result Out := ok (out.adapted ⟨i⟩)

def rayon.iter.IndexedParallelIterator.with_min_len.default {Self Item Out : Type}
    [out : Adapts Self (rayon.iter.len.MinLen Self) Out]
    (_ : rayon.iter.IndexedParallelIterator Self Item) (i : Self) (_ : Std.Usize) : Result Out := ok (out.adapted ⟨i⟩)

def rayon.iter.IndexedParallelIterator.with_max_len.default {Self Item Out : Type}
    [out : Adapts Self (rayon.iter.len.MaxLen Self) Out]
    (_ : rayon.iter.IndexedParallelIterator Self Item) (i : Self) (_ : Std.Usize) : Result Out := ok (out.adapted ⟨i⟩)

/-! ## Results -/

def alloc.vec.Vec.Insts.RayonIterFromParallelIterator (T : Type) :
    rayon.iter.FromParallelIterator (alloc.vec.Vec T) T where
  from_items i := vec i.all

/-- What the vector had is gone. -/
def rayon.iter.IndexedParallelIterator.collect_into_vec.default {Self Item : Type} (inst : rayon.iter.IndexedParallelIterator Self Item)
    (i : Self) (_ : alloc.vec.Vec Item) : Result (alloc.vec.Vec Item) := do
  let items ← inst.ParallelIteratorInst.drive i
  vec items.all

def alloc.vec.Vec.Insts.RayonIterParallelExtend (T : Type) : rayon.iter.ParallelExtend (alloc.vec.Vec T) T where
  extend_items v i := vec (v.val ++ i.all)

/-- `none` if any item is. -/
def core.option.Option.Insts.RayonIterFromParallelIteratorOption {C T : Type}
    (inst : rayon.iter.FromParallelIterator C T) : rayon.iter.FromParallelIterator (Option C) (Option T) where
  from_items i :=
    if i.all.all Option.isSome then do
      let i ← i.mapRuns fun _ xs => ok (xs.filterMap id)
      let all ← inst.from_items i
      ok (some all)
    else ok none

/-- Some error, if there is one: the schedule decides which. -/
def core.result.Result.Insts.RayonIterFromParallelIteratorResult {C T : Type} (E : Type)
    (inst : rayon.iter.FromParallelIterator C T) :
    rayon.iter.FromParallelIterator (core.result.Result C E) (core.result.Result T E) where
  from_items i :=
    let errors := i.all.filterMap fun | .Err e => some e | .Ok _ => none
    match errors[i.par.pick errors.length]? <|> errors.head? with
    | some e => ok (.Err e)
    | none => do
      let i ← i.mapRuns fun _ xs => ok (xs.filterMap fun | .Ok x => some x | .Err _ => none)
      let all ← inst.from_items i
      ok (.Ok all)

namespace rayon.iter.ParallelIterator

def collect.default {Self C Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (into : rayon.iter.FromParallelIterator C Item) (i : Self) : Result C := do
  let items ← inst.drive i
  into.from_items items

/-- What one worker makes of its run. -/
def fold {OP ID Item : Type} (op : core.ops.function.Fn OP (Item × Item) Item)
    (identity : core.ops.function.Fn ID Unit Item) (id : ID) (f : OP) (xs : List Item) : Result Item := do
  let start ← identity.call id ()
  xs.foldlM (fun a x => op.call f (a,x)) start

/-- One value for each run, starting from `identity`, and then `op` on neighbours. -/
def reduce.default {Self OP ID Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (op : core.ops.function.Fn OP (Item × Item) Item) (identity : core.ops.function.Fn ID Unit Item)
    (i : Self) (id : ID) (f : OP) : Result Item := do
  let i ← inst.drive i
  i.runs.join (fold op identity id f) fun a b => op.call f (a,b)

/-- `map` over items that have borrows inside, with a closure that writes to them. -/
def map.lent {Self F Item R : Type} (_ : rayon.iter.ParallelIterator Self Item) (_ : Writes F Item (R × Item)) (i : Self) (f : F) :
    Result (rayon.iter.map.Map Self F × (rayon.iter.map.Map Self F → Self)) := ok (⟨i,f⟩,(·.base))

def collect.lent {C F Item R : Type} (mapped : Lent (rayon.vec.IntoIter Item) F Item R) (into : rayon.iter.FromParallelIterator C R)
    (i : rayon.iter.map.Map (rayon.vec.IntoIter Item) F) : Result (C × rayon.iter.map.Map (rayon.vec.IntoIter Item) F) := do
  let items ← mapped.inst.drive i.base
  let done ← items.mapRuns fun _ => each (mapped.fn.call i.f)
  let out ← done.mapRuns fun _ xs => ok (xs.map (·.1))
  let all ← into.from_items out
  let base ← (lendsVec Item).put i.base (done.all.map (·.2))
  ok (all,{ i with base := base })

def any.default {Self P Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (fn : core.ops.function.Fn P Item Bool) (i : Self) (p : P) : Result Bool := do
  let items ← inst.drive i
  let found ← each (fn.call p) items.all
  ok (found.any id)

def all.default {Self P Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (fn : core.ops.function.Fn P Item Bool) (i : Self) (p : P) : Result Bool := do
  let items ← inst.drive i
  let found ← each (fn.call p) items.all
  ok (found.all id)

def count.default {Self Item : Type} (inst : rayon.iter.ParallelIterator Self Item) (i : Self) : Result Std.Usize := do
  let items ← inst.drive i
  index items.all.length

/-- The larger of two items, and the second if they are equal. -/
def larger {Item : Type} (ord : core.cmp.Ord Item) (a b : Item) : Result Item := do
  let order ← ord.cmp a b
  ok (if order = .gt then a else b)

def max.default {Self Item : Type} (inst : rayon.iter.ParallelIterator Self Item) (ord : core.cmp.Ord Item) (i : Self) :
    Result (Option Item) := do
  let items ← inst.drive i
  match items.all with
  | [] => ok none
  | x :: xs => do
    let most ← xs.foldlM (larger ord) x
    ok (some most)

def find_first.default {Self P Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (fn : core.ops.function.Fn P Item Bool) (i : Self) (p : P) : Result (Option Item) := do
  let items ← inst.drive i
  let found ← chosen (fn.call p) items.all
  ok found.head?

/-- Some match, if there is one: the schedule decides which. -/
def find_any.default {Self P Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (fn : core.ops.function.Fn P Item Bool) (i : Self) (p : P) : Result (Option Item) := do
  let i ← inst.drive i
  let found ← chosen (fn.call p) i.all
  ok (found[i.par.pick found.length]? <|> found.head?)

def find_map_first.default {Self P R Item : Type} (inst : rayon.iter.ParallelIterator Self Item)
    (fn : core.ops.function.Fn P Item (Option R)) (i : Self) (p : P) : Result (Option R) := do
  let items ← inst.drive i
  let found ← kept (fn.call p) items.all
  ok found.head?

/-- What Rayon asks of a `Result` in `try_for_each`: whether it goes on, and the value of a run without a failure. -/
structure _root_.rayon.iter.private.Try (Self Output : Type) where
  goes_on : Self → Bool
  from_output : Output → Self

def _root_.core.result.Result.Insts.RayonIterPrivateTryTResultNeverE (T E : Type) :
    rayon.iter.private.Try (core.result.Result T E) T where
  goes_on | .Ok _ => true | .Err _ => false
  from_output := .Ok

/-- `for_each` gives a closure that writes its items back to the iterator. -/
class ForEach (Closure Self : Type) (F : outParam Type) (Item : Type) (Out : outParam Type) where
  run : Closure → rayon.iter.ParallelIterator Self Item → Self → F → Result Out

instance {Self F Item : Type} : ForEach (core.ops.function.Fn F Item Unit) Self F Item Unit where
  run fn inst i f := do
    let items ← inst.drive i
    let _ ← each (fn.call f) items.all
    ok ()

instance {Self F Item Back : Type} [lends : Lends Self Back] : ForEach (Writes F Item Back) Self F Item Self where
  run fn inst i f := do
    let items ← inst.drive i
    let out ← each (fn.call f) items.all
    lends.put i out

instance {Self F Item X Y : Type} [lends : LendsTwo Self X Y] : ForEach (Writes F Item (X × Y)) Self F Item (Self × Self) where
  run fn inst i f := do
    let items ← inst.drive i
    let out ← each (fn.call f) items.all
    let i ← lends.put i out
    ok (i,i)

instance {Self F Item X Y W : Type} [lends : LendsThree Self X Y W] :
    ForEach (Writes F Item (X × Y × W)) Self F Item (Self × Self × Self) where
  run fn inst i f := do
    let items ← inst.drive i
    let out ← each (fn.call f) items.all
    let i ← lends.put i out
    ok (i,i,i)

def for_each.default {Closure Self F Item Out : Type} [each : ForEach Closure Self F Item Out]
    (inst : rayon.iter.ParallelIterator Self Item) (fn : Closure) (i : Self) (f : F) : Result Out :=
  each.run fn inst i f

/-- The state `F` follows from the closure, whose type may be a name for it. -/
class TryEach (Closure Self : Type) (F : outParam Type) (Item R : Type) (Out : outParam Type) where
  run : Closure → rayon.iter.ParallelIterator Self Item → rayon.iter.private.Try R Unit → Self → F → Result Out

/-- Some failure, if there is one: the schedule decides which. -/
instance {Self F Item R : Type} : TryEach (core.ops.function.Fn F Item R) Self F Item R R where
  run fn inst stops i f := do
    let i ← inst.drive i
    let all ← each (fn.call f) i.all
    let failed := all.filter fun r => !stops.goes_on r
    ok ((failed[i.par.pick failed.length]? <|> failed.head?).getD (stops.from_output ()))

/-- After a failure, the schedule decides which other items were written. So this fails then,
and gives a result only if every call goes on. -/
instance {Self F Item R Back : Type} [lends : Lends Self Back] :
    TryEach (Writes F Item (R × Back)) Self F Item R (R × Self) where
  run fn inst stops i f := do
    let items ← inst.drive i
    let out ← each (fn.call f) items.all
    if out.all (stops.goes_on ·.1) then
      let i ← lends.put i (out.map (·.2))
      ok (stops.from_output (),i)
    else fail .undef

def try_for_each.default {Closure Self F Item R Out : Type} [each : TryEach Closure Self F Item R Out]
    (inst : rayon.iter.ParallelIterator Self Item) (fn : Closure) (stops : rayon.iter.private.Try R Unit) (i : Self) (f : F) :
    Result Out :=
  each.run fn inst stops i f

/-- Each half goes to its own collection, in order. -/
def unzip.default {Self A B FromA FromB : Type} (inst : rayon.iter.ParallelIterator Self (A × B)) {Item : Type}
    (_ : rayon.iter.ParallelIterator Self Item) (emptyA : core.default.Default FromA)
    (a : rayon.iter.ParallelExtend FromA A) (emptyB : core.default.Default FromB)
    (b : rayon.iter.ParallelExtend FromB B) (i : Self) : Result (FromA × FromB) := do
  let i ← inst.drive i
  let left ← i.mapRuns fun _ xs => ok (xs.map (·.1))
  let right ← i.mapRuns fun _ xs => ok (xs.map (·.2))
  let a0 ← emptyA.default
  let b0 ← emptyB.default
  let a ← a.extend_items a0 left
  let b ← b.extend_items b0 right
  ok (a,b)

end rayon.iter.ParallelIterator

/-- `for_each` for a closure that writes its items and has its own way to run the work nested in each call. -/
def bald_par.ParIteratorExt.for_each_par.default {Self F Item Back : Type} [lends : Lends Self Back] (ext : bald_par.ParIteratorExt Self Item)
    (fn : Writes F (bald_par.Par × Item) Back) (i : Self) (f : F) : Result Self := do
  let items ← ext.ParallelIteratorInst.drive i
  let out ← bald_par.eachAt (fun k x => fn.call f (items.par.child k,x)) 0 items.all
  lends.put i out

def bald_par.Par.extend {T C I Iter : Type} (into : rayon.iter.ParallelExtend C T)
    (items : rayon.iter.IntoParallelIterator I Iter T) (par : Par) (c : C) (i : I) : Result C := do
  let iter ← items.into_par_iter par i
  let all ← items.ParallelIteratorInst.drive iter
  into.extend_items c all

/-! ## Sorts

The order must be a strict weak order of the elements that are there. Nothing is
known about sorting with another one. Rust promises no order of equal elements from
an unstable sort, and neither does this: `ties` is any permutation. -/

namespace bald_par.sort
universe u

/-- `cmp` returns for these elements, and `below` is the strict weak order that it describes. -/
def Order {T : Type u} (cmp : T → T → Result Ordering) (xs : List T) (below : T → T → Bool) : Prop :=
  (∀ a ∈ xs, ∀ b ∈ xs, ∃ o, cmp a b = ok o ∧ (o = .lt ↔ below a b = true)) ∧
  (∀ a ∈ xs, ∀ b ∈ xs, below a b = true → below b a = false) ∧
  (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, below b a = false → below c b = false → below c a = false)

/-- Insertion sort, to evaluate the sorts. The logic does not see it. -/
def insert {T : Type u} (cmp : T → T → Result Ordering) (x : T) : List T → Result (List T)
  | [] => ok [x]
  | y :: rest => Std.bind (cmp x y) fun o =>
      if o = .lt then ok (x :: y :: rest) else Std.bind (insert cmp x rest) fun rest => ok (y :: rest)

@[inherit_doc insert]
def eval {T : Type u} (cmp : T → T → Result Ordering) (s : Slice T) : Result (Slice T) :=
  Std.bind (s.val.foldlM (fun out x => insert cmp x out) []) fun out =>
    if h : out.length ≤ Usize.max then ok (.from out h) else fail .panic

open Classical in
/-- Equal elements keep the order that they had. -/
@[implemented_by eval]
def stable {T : Type u} (cmp : T → T → Result Ordering) (s : Slice T) : Result (Slice T) :=
  if h : ∃ below, Order cmp s.val below then
    ok (.from (s.val.mergeSort fun a b => !h.choose b a) (by rw [List.length_mergeSort]; exact s.property))
  else core.slice.Slice.unlawful s

@[implemented_by eval]
def unstable {T : Type u} (cmp : T → T → Result Ordering) (s : Slice T) : Result (Slice T) :=
  stable cmp (.from (core.slice.Slice.ties s.val).val (by
    rw [(core.slice.Slice.ties s.val).property.length_eq]; exact s.property))

/-- The order of keys. -/
def keyed {T K F : Type} (ord : core.cmp.Ord K) (key : core.ops.function.Fn F T K) (f : F) (a b : T) :
    Result Ordering := do
  let x ← key.call f a
  let y ← key.call f b
  ord.cmp x y

end bald_par.sort

namespace bald_par

def Par.sort {T : Type} (ord : core.cmp.Ord T) (_ : Par) (s : Slice T) : Result (Slice T) := sort.stable ord.cmp s

def Par.sort_by {T F : Type} (cmp : core.ops.function.Fn F (T × T) Ordering) (_ : Par) (s : Slice T) (f : F) :
    Result (Slice T) := sort.stable (fun a b => cmp.call f (a,b)) s

def Par.sort_by_key {T K F : Type} (ord : core.cmp.Ord K) (key : core.ops.function.Fn F T K) (_ : Par) (s : Slice T)
    (f : F) : Result (Slice T) := sort.stable (sort.keyed ord key f) s

def Par.sort_by_cached_key {T K F : Type} (ord : core.cmp.Ord K) (key : core.ops.function.Fn F T K) (_ : Par)
    (s : Slice T) (f : F) : Result (Slice T) := sort.stable (sort.keyed ord key f) s

def Par.sort_unstable {T : Type} (ord : core.cmp.Ord T) (_ : Par) (s : Slice T) : Result (Slice T) :=
  sort.unstable ord.cmp s

def Par.sort_unstable_by {T F : Type} (cmp : core.ops.function.Fn F (T × T) Ordering) (_ : Par) (s : Slice T) (f : F) :
    Result (Slice T) := sort.unstable (fun a b => cmp.call f (a,b)) s

def Par.sort_unstable_by_key {T K F : Type} (ord : core.cmp.Ord K) (key : core.ops.function.Fn F T K) (_ : Par)
    (s : Slice T) (f : F) : Result (Slice T) := sort.unstable (sort.keyed ord key f) s

/-! ## Jobs -/

/-- Each job has a `Par` of its own. -/
def Par.join {A B F G : Type} (first : core.ops.function.FnOnce F Par A) (second : core.ops.function.FnOnce G Par B)
    (par : Par) (f : F) (g : G) : Result (A × B) := do
  let a ← first.call_once f (par.child 0)
  let b ← second.call_once g (par.child 1)
  ok (a,b)

/-- A cell that is filled once. A reader sees the value that is there, or the one that its own closure makes: another
thread can only have stored what the same closure makes. -/
structure Once (T : Type) where
  value : Option T

def Once.new (T : Type) : Result (Once T) := ok ⟨none⟩

def Once.get_or_init {T F : Type} (init : core.ops.function.FnOnce F Unit T) (cell : Once T) (f : F) : Result T :=
  match cell.value with
  | some x => ok x
  | none => init.call_once f ()

/-- The same for a cell that several threads may fill at once, of which one wins. -/
structure RaceOnce (T : Type) where
  value : Option T

def RaceOnce.new (T : Type) : Result (RaceOnce T) := ok ⟨none⟩

end bald_par

/-! ## Runs of known length -/

/-- The items of a sequential iterator that has to have `n` of them. -/
def bald_par.exactly {I T : Type} (next : I → Result (Option T × I)) : Nat → I → Result (List T)
  | 0, it => do
    let (last,_) ← next it
    if last.isSome then fail .panic else ok []
  | n+1, it => do
    let (first,it) ← next it
    match first with
    | none => fail .panic
    | some x => do
      let rest ← exactly next n it
      ok (x :: rest)

/-- `runs::collect` of `bald-parallel-write`: the items of all runs. `offset i` is the number of items before run `i`, and
each run has to have, and to say that it has, those up to `offset (i+1)`. -/
def bald_par.collectRuns {I T : Type} (offset : Std.Usize → Result Std.Usize) (size_hint : I → Result (Std.Usize × Option Std.Usize))
    (next : I → Result (Option T × I)) (runs : Items I) : Result (alloc.vec.Vec T) := do
  let zero ← offset 0#usize
  massert (zero = 0#usize)
  let numbers ← numbered 0 runs.all
  let parts ← each (fun (i,run) => do
    let start ← offset i
    let after ← i + 1#usize
    let stop ← offset after
    let len ← stop - start
    let hint ← size_hint run
    massert (hint = (len,some len))
    exactly next len.val run) numbers
  vec parts.flatten

/-- A pool only decides who does the work. -/
def rayon_core.thread_pool.ThreadPool : Type := Unit

def bald_par.Par.install_in {R F : Type} (job : core.ops.function.FnOnce F Par R) (par : Par)
    (_ : rayon_core.thread_pool.ThreadPool) (f : F) : Result R := job.call_once f (par.child 0)
