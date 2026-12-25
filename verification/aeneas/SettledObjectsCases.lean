import ElfReplaceSettle

/-! Three objects. Section 0 of object 0 is a root and asks object 1 for its section 1. That asks object 2 for its section 0
and object 0 for its section 2. Object 2 asks itself for its section 1 once it keeps anything. An object keeps its roots. -/
open Aeneas Aeneas.Std Result bald_elf_replace_settle
namespace SettledObjectsCases

abbrev Kept := List Nat

def uses (k s : Nat) : List (Std.Usize × Std.Usize) :=
  if k = 0 ∧ s = 0 then [(1#usize,1#usize)] else if k = 1 ∧ s = 1 then [(2#usize,0#usize),(0#usize,2#usize)] else []
def whole (k : Nat) (kept : Kept) : List (Std.Usize × Std.Usize) := if k = 2 ∧ kept ≠ [] then [(2#usize,1#usize)] else []

def worked (again : Slice Std.Usize) (roots : Slice (alloc.vec.Vec Std.Usize)) (states : Slice (Option Kept)) : Slice (Option Kept) :=
  .from (states.val.mapIdx fun k old => if k ∈ again.val.map (·.val) then some ((roots.val[k]?.map (·.val.map (·.val))).getD []) else old)
    (by simp)

/-- Hand each to `ask`. -/
def tell (has : Unit → Kept → Std.Usize → Result Bool) (states : Slice (Option Kept)) :
    rounds.Asked → List (Std.Usize × Std.Usize) → Result rounds.Asked
  | a,[] => ok a
  | a,x :: rest => do
    let b ← rounds.Asked.ask ⟨fun _ _ _ s => ok (.Ok (),s),has,fun _ _ _ _ a => ok a,fun _ _ _ _ a => ok a⟩ a () states x.1 x.2
    tell has states b rest

def has (_ : Unit) (kept : Kept) (s : Std.Usize) : Result Bool := ok (kept.contains s.val)

def objects : rounds.Objects Unit Kept where
  keep _ again roots states := ok (.Ok (),worked again roots states)
  has := has
  uses _ k s states a := tell has states a (uses k.val s.val)
  whole _ k kept states a := tell has states a (whole k.val kept)

def roots : alloc.vec.Vec (alloc.vec.Vec Std.Usize) :=
  .from [.from [0#usize] (by simp; scalar_tac),.new _,.new _] (by simp; scalar_tac)
def blank : alloc.vec.Vec Bool := .from [false,false,false] (by simp; scalar_tac)
def read : alloc.vec.Vec (alloc.vec.Vec Bool) := .from [blank,blank,blank] (by simp; scalar_tac)
def states : alloc.vec.Vec (Option Kept) := .from [none,none,none] (by simp; scalar_tac)

def kept : List (Option Kept) :=
  match (rounds.settle objects roots read states ()).match with
  | .ok (.Ok out) => out.val
  | _ => []
/-- Object 1 keeps what a section asks for. -/
def SettledUses : Option Kept := kept[1]?.join
/-- Object 2 keeps what it asks of itself. -/
def SettledWhole : Option Kept := kept[2]?.join
/-- Each object is worked out again, which was in the first round too. -/
def SettledAgain : Nat := (kept.flatMap fun k => k.getD []).length
/-- Object 0 keeps the section that another object asked for. -/
def SettledRoot : Option Kept := kept[0]?.join
end SettledObjectsCases
