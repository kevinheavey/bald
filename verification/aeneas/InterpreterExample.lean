import Interpreter

/-! The theorem about PT_INTERP says something about an ordinary program: one whose loader has the name of 8 bytes. -/
open Aeneas Aeneas.Std Result bald_layout_script_phdr_members
namespace InterpreterExample

/-- The table of names has no `.interp`. The other functions of other crates don't matter here. -/
inductive World : Type
instance : Foreign World := by constructor <;> exact Unit
instance : Calls World := by constructor <;> intros <;> first | exact ok none | exact default

def section_ (size : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Array.to_slice (Array.make 7#usize [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8]), flags := 2#u64, sh_type := 1#u32, script_command := none, align := 1#u64, size
    entsize := 0#u64, addr := 0#u64, lma := default, offset := default, rank := 0#u16, mbind_node := 0#u16, inputs := default, script_name_primary := false
    backend_metadata := default, script_input_policy := default }

/-- PT_INTERP describes the section that Bald made for the name of the loader. It would leave out an empty one. -/
theorem example_loader (size : Std.U64) : interpreter_section (.from [section_ size] (by simp; scalar_tac)) [] (.from [] (by simp)) (some 0#u32) =
    ok (if 0 < size.val then some 0#u32 else none) := by
  rw [Interpreter.loaded (found := some 0#u32) (plain := rfl) (own := fun _ => rfl) (else_ := fun h => by cases h) (there := fun id e => by cases e; simp)]
  by_cases h : 0 < size.val
  · simp [Option.filter,section_,h]; decide
  · simp [Option.filter,section_,h]

theorem nothing : Interpreter.by_name (σ := World) [] = ok none := by
  simp only [Interpreter.by_name,interpreter_section.closure.Insts.CoreOpsFunctionFnOnceTupleOptionOutputSectionId.call_once,lift,bind_ok]
  exact (Straight.pass (x := none) rfl _).trans (by simp [core.option.Option.copied])

/-- Without the name of a loader and without inputs with this name, there is no PT_INTERP. -/
theorem example_static : interpreter_section (.from [section_ 8#u64] (by simp; scalar_tac)) [] (.from [] (by simp)) none = ok none := by
  rw [Interpreter.loaded (found := none) (plain := rfl) (own := fun h => by cases h) (else_ := fun _ => nothing) (there := fun id e => by cases e)]
  rfl

#print axioms example_loader
#print axioms example_static
end InterpreterExample
