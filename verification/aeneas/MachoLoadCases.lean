import MachoDriverSelection

/-! Small archives where another order of loading shows. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
namespace MachoLoadCases

def few {α} (l : List α) (h : l.length ≤ 64 := by decide) : Slice α := .from l (by have : 64 ≤ Std.Usize.max := by scalar_tac
                                                                                   omega)
def list {α} (l : List α) (h : l.length ≤ 64 := by decide) : alloc.vec.Vec α := ⟨few l h⟩

abbrev each := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize

/-- What each member defines, as a closure. -/
def lookup : core.ops.function.Fn (List (Slice Std.Usize)) Std.Usize (Slice Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun ds m => ok (ds.getD m.val (few [])) }, call_mut := fun ds m => ok ((ds.getD m.val (few [])),ds) }
  call ds m := ok (ds.getD m.val (few []))

/-- Keep what was loaded, and for which name. -/
def log : core.ops.function.FnMut (List (Std.Usize × Option Std.Usize)) (Std.Usize × Option Std.Usize) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut l x := ok ((),l ++ [x])

/-- The members in the image's order, with their places in the order of loading. -/
def loads (definers : Slice Std.Usize) (defines : List (Slice Std.Usize)) (refers : Slice (alloc.vec.Vec Std.Usize)) (eager roots forced : Slice Std.Usize) :
    Option (List (Nat × Nat)) :=
  match (extract each each each lookup log ⟨definers,refers,forced⟩ eager roots defines []).match with
  | .ok v => some (v.val.map fun x => (x.member.val,x.read.val))
  | _ => none

/-- The last member asks for the names of the others. -/
def three (roots forced : List Std.Usize) (h : roots.length ≤ 64 := by decide) (h' : forced.length ≤ 64 := by decide) :=
  loads (few [0#usize,1#usize,2#usize]) [few [0#usize],few [0#usize,1#usize],few [2#usize]] (few [list [],list [],list [1#usize,0#usize]]) (few []) (few roots h) (few forced h')

/-- The member that is loaded for the name is read first and placed last. -/
def LoadNow := three [2#usize] []
def LoadForced := three [] [2#usize]
def LoadDefined := loads (few [0#usize]) [few [0#usize]] (few [list []]) (few [0#usize]) (few [0#usize]) (few [])
/-- Nothing asks for the first member. -/
def LoadIdle := loads (few [0#usize,1#usize]) [few [0#usize],few [1#usize]] (few [list [],list []]) (few []) (few [1#usize]) (few [])
/-- The 34th name. -/
def LoadBit := loads (few (List.replicate 33 0#usize ++ [1#usize])) [few [],few [33#usize]] (few [list [],list []]) (few []) (few [33#usize]) (few [])

/-! Two archive members and two objects. The first member defines name 0, and the second names 1 and 2. The first object asks for 2, and the second for 0. -/

def ordered (order roots : List Std.Usize) (h : order.length ≤ 64 := by decide) (h' : roots.length ≤ 64 := by decide) : Option (List Nat) :=
  match (ordered.extract log ⟨few [0#usize,1#usize,1#usize],few [list [0#usize],list [1#usize,2#usize],list [],list []],
    few [list [],list [],list [2#usize],list [0#usize]],few order h,few [false,false,true,true]⟩ (few roots h') []).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- The object comes after the archive, or before it. -/
def LoadBack := ordered [1#usize,2#usize] []
def LoadAhead := ordered [2#usize,1#usize] []
def LoadLate := ordered [1#usize,2#usize] []
def LoadPlace := ordered [3#usize,0#usize,1#usize,2#usize] [1#usize]

/-! Names that libraries hide. -/

def firsts : shadow.Firsts (List (Nat × Nat)) Std.Usize where
  enter w n i := ok (w ++ [(n.val,i.val)])

def isWeak : core.ops.function.Fn Std.Usize Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun w n => ok (w = n) }, call_mut := fun w n => ok (decide (w = n),w) }
  call w n := ok (w = n)

/-- Input 4 exports 7 and 8, and 8 is weak. -/
def HideWeak : Option (List (Nat × Nat)) :=
  match (shadow.enter core.marker.CopyUsize firsts (core.iter.traits.iterator.IteratorSliceIter Std.Usize) isWeak [] ⟨few [7#usize,8#usize],0⟩ 8#usize 4#usize).match with
  | .ok w => some w
  | _ => none

/-- An input with weak exports after one without. -/
def HideMixed : Option (Bool × Nat) :=
  match (shadow.again 5#usize true 9#usize).match with
  | .ok (b,e) => some (b,e.val)
  | _ => none

/-- The library comes after the archive. -/
def HideAfter : Option Bool :=
  match (shadow.hides (some 1#usize) (some 1#usize)).match with
  | .ok b => some b
  | _ => none

/-! The lists of the driver. -/

def half : core.ops.function.Fn Unit Std.Usize (Option Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (if n = 7#usize then none else some n) }, call_mut := fun _ n => ok (if n = 7#usize then none else some n,()) }
  call _ n := ok (if n = 7#usize then none else some n)

/-- No member defines name 7. -/
def ListNumbers : Option (List Nat) :=
  match (lists.numbers (core.iter.traits.iterator.IteratorSliceIter Std.Usize) half ⟨few [5#usize,7#usize,6#usize],0⟩ ()).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Two objects and three members, in the order of the command. -/
def ListOrder : Option (List Nat) :=
  match (lists.members_first (few [0#usize,2#usize,3#usize,1#usize,4#usize]) 2#usize 3#usize).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

def ListHidden : Option Bool :=
  match (lists.shown 4#usize true).match with
  | .ok v => some (v = core.num.Usize.MAX)
  | _ => none
end MachoLoadCases
