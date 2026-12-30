import MachoSymbolPlan

/-! Small links with several definitions of a name, by one thread. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
namespace MachoChoiceCases

def least : choose.Least (List Std.U64) where
  load w n := ok (w.getD n.val 0#u64,w)
  lower w n x := ok (w.set n.val x)

def bits : choose.Kinds (List Std.U8) where
  load w n := ok (w.getD n.val 0#u8,w)
  set w n x := ok (w.getD n.val 0#u8,w.set n.val (w.getD n.val 0#u8 ||| x))

/-- A definition: its object, its row there, its name and its kind. -/
abbrev Def := Std.Usize × Std.Usize × Std.Usize × Std.U8

/-- What each definition gets for its name, whether two were strong, and the bits of the two names. -/
def link (ds : List Def) : Option (List (Option (Nat × Nat)) × Bool × List Nat) :=
  let start : List Std.U64 × List Std.U64 × List Std.U8 × Bool := ([core.num.U64.MAX,core.num.U64.MAX],[core.num.U64.MAX,core.num.U64.MAX],[0#u8,0#u8],false)
  match (do
      let (first,chosen,kinds,repeated) ← ds.foldlM (init := start) fun (first,chosen,kinds,repeated) (o,s,n,kind) => do
        let p ← choose.position o s
        let (again,first,chosen,kinds) ← choose.offer least bits (first,chosen) kinds n kind p
        ok (first,chosen,kinds,repeated || again)
      let got ← ds.mapM fun (o,s,n,_) => do
        let p ← choose.position o s
        choose.choice (first.getD n.val 0#u64) (chosen.getD n.val 0#u64) p
      ok (got.map (·.map fun x => (x.1.val,x.2.val)),repeated,kinds.map (·.val)) : Result _).match with
  | .ok x => some x
  | _ => none

/-- A weak definition (bits 2 and 4) comes before the strong one. -/
def ChooseStrong := link [(0#usize,3#usize,0#usize,6#u8),(1#usize,5#usize,0#usize,1#u8)]
/-- The second object comes first. -/
def ChooseLeast := link [(1#usize,0#usize,1#usize,6#u8),(0#usize,7#usize,1#usize,6#u8)]
def ChooseFirst := link [(0#usize,1#usize,0#usize,1#u8)]
def ChooseTwice := link [(0#usize,1#usize,0#usize,1#u8),(1#usize,1#usize,0#usize,1#u8)]
/-- A hidden weak copy, and one that isn't. -/
def ChooseKinds := link [(0#usize,1#usize,0#usize,2#u8),(1#usize,1#usize,0#usize,6#u8)]
def ChoosePlace := (match (choose.position 1#usize 2#usize).match with | .ok p => some p.val | _ => none : Option Nat)

/-- The size, alignment and visibility of two tentative definitions together. -/
def both (n k : Std.U64 × Std.U32 × Bool) : Option (Nat × Nat × Bool) :=
  match (tentative.add ⟨n.1,n.2.1,n.2.2,0#usize⟩ ⟨k.1,k.2.1,k.2.2,1#usize⟩).match with
  | .ok d => some (d.size.val,d.align.val,d.private)
  | _ => none

def storage (size : Std.U64) : Option Nat := match (tentative.alignment size 0#u8 15#u8).match with | .ok a => some a.val | _ => none

/-- The larger definition is hidden, and the smaller one has the stricter alignment. -/
def TentativeSize := both (4#u64,4#u32,false) (8#u64,3#u32,true)
def TentativeAlign := both (8#u64,3#u32,true) (4#u64,4#u32,false)
def TentativeCap := storage 100000#u64
def TentativePower := storage 16#u64

/-- The first letter of a name. -/
def letter : core.ops.function.Fn Std.U8 Unit Std.U8 where
  FnMutInst := { FnOnceInst := { call_once := fun x _ => ok x }, call_mut := fun x _ => ok (x,x) }
  call x _ := ok x

/-- An external number, and a weak function that every user has a copy of. -/
def KindNumber := (match (choose.defines ⟨0#u32,3#u8,0#u8,0#u16,7#u64⟩).match with | .ok b => some b | _ => none : Option Bool)
def KindHidden := (match (choose.kind letter ⟨0#u32,15#u8,1#u8,192#u16,0#u64⟩ 95#u8).match with | .ok b => some b.val | _ => none : Option Nat)

/-! The table before the aliases. Names 1 to 3 have definitions, and the one of 1 is a number. -/

/-- Names with the kind of their definition: 0 is a number, 1 a place and 2 the header. -/
def table : globals.Globals (List (Nat × Nat)) Std.Usize where
  contains g n := ok (g.lookup n.val).isSome
  is_number g n := ok (g.lookup n.val == some 0)
  put_header g n := ok ((n.val,2) :: g.filter (·.1 != n.val))
  remove g n := ok (g.filter (·.1 != n.val))

def weakly : globals.Weak (List Nat) Std.Usize where
  contains w n := ok (w.contains n.val)
  remove w n := ok (w.contains n.val,w.filter (· != n.val))

abbrev through := core.iter.traits.iterator.IteratorSliceIter Std.Usize

def names (l : List Std.Usize) (h : l.length ≤ 64 := by decide) : core.slice.iter.Iter Std.Usize := ⟨.from l (h.trans (by scalar_tac)),0⟩

def begin_ : List (Nat × Nat) := [(1,0),(2,1),(3,1)]

/-- Only name 3 is weak. -/
def GlobalAlias : Option (List (Nat × Nat)) :=
  match (globals.displace core.marker.CopyUsize table weakly through begin_ [3] (names [2#usize,3#usize])).match with
  | .ok (g,_) => some g
  | _ => none

def GlobalHeader : Option (Option Nat × List (Nat × Nat)) :=
  match (globals.define_headers core.marker.CopyUsize table weakly through begin_ [3] (names [3#usize,2#usize])).match with
  | .ok (o,g) => some (o.map (·.val),g)
  | _ => none

/-- Something kept refers to name 4 only. -/
def isFour : core.ops.function.Fn Unit Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (n = 4#usize) }, call_mut := fun _ n => ok (decide (n = 4#usize),()) }
  call _ n := ok (n = 4#usize)

def GlobalNumber : Option (List (Nat × Nat)) :=
  match (globals.drop_numbers core.marker.CopyUsize table isFour through ((4,0) :: begin_) (names [1#usize,2#usize,4#usize]) ()).match with
  | .ok g => some g
  | _ => none
end MachoChoiceCases
