import LayoutBinSframe

/-! The inputs found in file 7 for two sections placed in output 3, of which the first is empty. -/
open Aeneas Aeneas.Std Result bald_layout_bin_sframe
open core.iter.traits.iterator
namespace SframeInputsCases

abbrev Item := Std.Usize × bald_layout_placement.Placement

def size : core.ops.function.Fn Unit Std.Usize Std.U64 where
  FnMutInst := {
    FnOnceInst := { call_once := fun _ i => ok (if i = 0#usize then 0#u64 else 9#u64) }
    call_mut := fun s i => ok (if i = 0#usize then 0#u64 else 9#u64,s) }
  call := fun _ i => ok (if i = 0#usize then 0#u64 else 9#u64)

def rows : Slice Item := .from [(0#usize,⟨~~~3#u32,0#u64⟩),(1#usize,⟨~~~3#u32,8#u64⟩)] (by simp; scalar_tac)

/-- The first input found, as its file and section. -/
def first : Option (Nat × Nat) :=
  let it := IteratorSliceIter Item
  let run := do
    let m ← tables it size 7#usize ⟨rows,0⟩ 3#u32 ()
    (IteratorMap (IteratorFilter (IteratorFilter it
      (tables.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool it size))
      (tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool it size))
      (tables.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PlacementInputSectionId it size)).next m
  match run.match with
  | .ok (some id,_) => some (id.file.val,id.section.val)
  | _ => none

/-- An empty section has no table. -/
def X98 : Bool := first == some (7,1)

def SframeFile : Bool := first.map (·.1) == some 7

end SframeInputsCases
