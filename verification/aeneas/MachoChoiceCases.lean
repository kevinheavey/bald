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
end MachoChoiceCases
