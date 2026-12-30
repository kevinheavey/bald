import MachoDylibPlan

/-! Three libraries, of which one goes, and the steps that decide it. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
namespace MachoDylibCases

def flags (l : List Bool) (h : l.length ≤ 3 := by simp) : Slice Bool := .from l (by scalar_tac)

/-- Whether an unused library that the link re-exports goes. -/
def DylibReexport : Option Bool :=
  match (drops true ⟨false,false,true,false,false,false,none⟩).match with
  | .ok r => some r
  | _ => none

def DylibSwap : Option (List Nat) :=
  match (keep ⟨.from [1#u8,2#u8,3#u8] (by simp; scalar_tac)⟩ (flags [true,false,false])).match with
  | .ok r => some (r.val.map (·.val))
  | _ => none

def DylibPlaces : Option (List (Option Nat)) :=
  match (renumber (flags [false,true,false])).match with
  | .ok r => some (r.val.map (·.map (·.val)))
  | _ => none

/-! ## The steps of a link -/

instance : Foreign Unit where
  type0 := Unit
instance : Calls Unit where
  function0 a _ := ok a
  function1 _ s := ok (s.val[0]?.map fun b => UScalar.cast .U32 b)

def vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)
def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)
def usual : bald_macho_core.DylibUse := ⟨false,false,false,false,false,false,none⟩

def library (title : String) (strippable : Bool := false) : bald_macho_dylib.MachoDylib :=
  ⟨false,vec [],strippable,title,vec [],vec [],vec [],vec [],1#u32,2#u32,0#usize,vec [],vec [],none,vec []⟩

/-- `a`, `b`, `a` again weakly, and `c`. -/
def combined := (combine (vec [library "a",library "b",library "a",library "c"]) (few [usual,usual,{ usual with weak := true }]) true).match

def ListPlace : Option (List String) := match combined with
  | .ok r => some (r.dylibs.val.map (·.install_name))
  | _ => none

def ListJoin : Option (List Bool) := match combined with
  | .ok r => some (r.uses.val.map (·.weak))
  | _ => none

/-- The first is weak and passes on the second, which nobody named, and the third, which somebody did. -/
def ListSpread : Option (List Bool) :=
  match (spread_weak (few [{ usual with weak := true },usual,usual])
    (few [{ usual with weak := true },{ usual with autolinked := true, reexport_parent := some 0#usize },{ usual with reexport_parent := some 0#usize }])
    (few [0#usize,1#usize,2#usize])).match with
  | .ok r => some (r.val.map (·.weak))
  | _ => none

/-- Two names of the first library, and one of the third. The link can do without the second and the third name. -/
def ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal := ⟨vec [1#u32,2#u32,3#u32],vec [(0#u32,1#i64),(1#u32,1#i64),(2#u32,3#i64)]⟩
def spares : bald_macho_name_map.NameSet := ⟨vec [6#u64],2#usize⟩
def imports : alloc.vec.Vec bald_macho_names.NameId := vec [0#u32,1#u32,2#u32]
abbrev given := core.iter.traits.collect.IntoIteratorVec bald_macho_names.NameId

def UnusedSource : Option (List Nat) := match (unused given 3#usize imports ordinals).match with
  | .ok r => some (r.val.map (·.val))
  | _ => none

def UnusedKept := UnusedSource

def weakened : Option (List Bool) := match (weaken_optional given (few [usual,usual,usual]) imports ordinals spares).match with
  | .ok r => some (r.val.map (·.weak))
  | _ => none

def WeakStrong := weakened
def WeakUnused := weakened

def LeaveSystem : Option (List Bool) :=
  match (leaving (few [0#usize,1#usize]) true (few [library "/usr/lib/libSystem.B.dylib",library "b",library "c"]) (few [usual,usual,usual])).match with
  | .ok r => some r.val
  | _ => none

def LeaveUses : Option (List Bool) :=
  match (remove (vec [library "a",library "b"]) (vec [usual,{ usual with weak := true }]) (few [true,false])).match with
  | .ok (_,_,r) => some (r.val.map (·.weak))
  | _ => none

/-- The second name was in the third library before. The first library has it now. -/
def moved : Option (List Bool) :=
  match (fulfil (few [⟨2#usize,0#usize,vec [vec [2#u8]]⟩]) spares ordinals () (few [usual,usual,usual])).match with
  | .ok r => some (r.val.map (·.autolinked))
  | _ => none

def HomeUsed := moved
def HomeParent := moved

/-- As above, but the one that the first passes on comes last. -/
def SpreadLast : Option (List Bool) :=
  match (spread_weak (few [{ usual with weak := true },usual])
    (few [{ usual with weak := true },{ usual with autolinked := true, reexport_parent := some 0#usize }]) (few [0#usize,1#usize])).match with
  | .ok r => some (r.val.map (·.weak))
  | _ => none

/-! ## The library of a name -/

/-- Names with their library, and the marked ones. -/
def providers : provide.Providers (List (Nat × Nat) × List Nat) Std.Usize Std.Usize where
  has w n := ok ((w.1.lookup n.val).isSome,w)
  set w n l := ok ((n.val,l.val) :: w.1,w.2)
  mark w n := ok (w.1,n.val :: w.2)
  is_marked w n := ok (w.2.contains n.val)
  unmark w n := ok (w.2.contains n.val,(w.1,w.2.filter (· != n.val)))

/-- The library of name 0, by the libraries that have it and whether it is weak there. -/
def provider (es : List (Std.Usize × Bool)) : Option (Option Nat) :=
  match (es.foldlM (fun w e => provide.offer core.marker.CopyUsize providers w 0#usize e.1 e.2) ([],[]) : Result _).match with
  | .ok w => some (w.1.lookup 0)
  | _ => none

def ProvideStrong := provider [(1#usize,true),(2#usize,false),(3#usize,false)]
def ProvideFirst := provider [(1#usize,false),(2#usize,false)]
def ProvideWeak := provider [(1#usize,true),(2#usize,true)]

/-- Library 1 has the name, and then the loader, which is 9, has it weak. -/
def ProvideLoader : Option (Option Nat) :=
  match (do let w ← provide.offer core.marker.CopyUsize providers ([],[]) 0#usize 1#usize false
            provide.offer_loader core.marker.CopyUsize providers w 0#usize 9#usize true).match with
  | .ok w => some (w.1.lookup 0)
  | _ => none

/-! ## The order of the search -/

def digit (n : Std.U8) : Str := Slice.from [n] (by scalar_tac)

/-- Library 5 passes on 3 and 2, library 3 passes on 4, and library 1 passes on 6. -/
def searched : Option (List Nat) :=
  let maps : search.Search := {
    lists := ⟨[(digit 53#u8,few ["3","2"]),(digit 51#u8,few ["4"]),(digit 49#u8,few ["6"])]⟩, aliases := ⟨[]⟩, seen := ⟨[digit 53#u8,digit 49#u8]⟩ }
  match (search.Search.order maps (alloc.vec.Vec.from [digit 53#u8,digit 49#u8] (by scalar_tac))).match with
  | .ok r => some (r.1.val.flatMap fun s => s.val.map (·.val - 48))
  | _ => none

def SearchNew := searched
def SearchSort := searched

def SearchTurn : Option (List Nat) :=
  match (search.all 4#usize (few [0#usize,1#usize,2#usize,3#usize,1#usize]) (few [0#usize,3#usize,1#usize,4#usize])).match with
  | .ok r => some (r.val.map (·.val))
  | _ => none
end MachoDylibCases
