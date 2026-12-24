import LayoutLocalValue

/-! Values of a local symbol in an output section at a high address. -/
open Aeneas Aeneas.Std Result
open bald_layout_local_value
namespace LocalValueCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- No table has an entry and every other call fails. -/
instance : Calls Unit := by
  constructor
  all_goals intros
  all_goals first | exact ok () | exact ok none | exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ none
  | exact id | constructor!)

/-- Section 1 starts 16 bytes into an output section, and the symbol 3 bytes into section 1. -/
def value (address : Std.U64) : Option Nat :=
  let symbol := { (by blank : bald_elf_abi.Sym) with st_shndx := 1#u16, st_value := 3#u64 }
  let object := { (by blank : bald_input_types.ObjectFile (σ := Unit)) with symbols := Slice.from [symbol] (by scalar_tac) }
  let place := { (by blank : bald_layout_placement.Placement) with out_sec := 0xffffffff#u32, offset := 16#u64 }
  let output := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with addr := address }
  let layout := { (by blank : LocalLayout (σ := Unit)) with
    outsecs := Slice.from [output] (by scalar_tac)
    placements := Slice.from [Slice.from [place,place] (by scalar_tac)] (by scalar_tac) }
  match (eager.visit false layout 0#usize object 0#usize 7#u64 0#u8).match with
  | .ok (_,v,_) => some v.val
  | _ => none

/-- The address of the output section and both offsets. -/
def LocalPlaced : Option Nat := value 100#u64

/-- An address over 4 GiB keeps all its bits. -/
def LocalWide : Option Nat := value 0x100000000#u64

end LocalValueCases
