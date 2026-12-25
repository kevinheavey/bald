import DsoFirstDefinition

/-! Libraries that are lists of names, and a search that takes the first thing it is given. -/
open Aeneas Aeneas.Std Result
open bald_dso_first_definition
namespace FirstDefinitionCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

instance shapes : Foreign Unit := by
  constructor
  case type3 => exact Slice (Slice Std.U8)
  all_goals exact Unit

/-- One thread, and a library that lists its names. -/
instance : Calls Unit where
  function0 _ _ _ _ := ok ⟨[]⟩
  function1 _ := fail .undef
  function2 _ _ := fail .undef
  function3 _ _ := fail .undef
  function4 into dsos _ := do
    let it ← into.into_iter dsos
    let (first,_) ← into.iteratorInst.next it
    ok (first.map fun x => (x.1,()))
  function5 u := ok ⟨some ⟨some ⟨some ⟨u,0⟩⟩,none⟩,⟨some ⟨none⟩,none⟩⟩
  function6 _ := ok 1#usize
  function7 _ := fail .undef
  function8 _ _ := fail .undef
  function9 _ _ := fail .undef
  function10 _ _ := fail .undef
  function11 _ _ := fail .undef
  function12 _ := fail .undef
  function13 _ _ := fail .undef
  function14 := ok 1#usize

/-- The name of one letter. -/
def letter (c : Std.U8) : Slice Std.U8 := .from [c] (by simp; scalar_tac)

/-- The first library has `a`, and the second one has `a` and `b`. -/
def libraries : alloc.vec.Vec (bald_dynamic.SharedObject (σ := Unit)) :=
  ⟨.from (α := Slice (Slice Std.U8)) [.from [letter 97#u8] (by simp; scalar_tac),.from [letter 97#u8,letter 98#u8] (by simp; scalar_tac)] (by simp; scalar_tac)⟩

/-- The place of the library that is asked first. -/
def NumberedLibraries : Option Nat := do
  let found ← value (FirstDefinitions.get (σ := Unit) ⟨libraries,none⟩ (.from [] (by simp)))
  found.map (·.1.val)

/-- Where the index leads for a name, in a link with so many names that there is one. -/
def indexed (c : Std.U8) : Option Nat := do
  let f ← value (FirstDefinitions.new (σ := Unit) .alone libraries 1048576#usize)
  let found ← value (FirstDefinitions.key (← f.index).slice (letter c))
  found.map (·.val)

def FirstOfTwo : Option Nat := indexed 97#u8
def SecondLibrary : Option Nat := indexed 98#u8

end FirstDefinitionCases
