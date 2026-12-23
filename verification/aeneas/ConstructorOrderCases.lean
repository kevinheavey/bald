import LayoutBinConstructors

/-! Four constructors, whose names compare against the order of their sections. -/
open Aeneas Aeneas.Std Result bald_layout_bin_constructors
namespace ConstructorOrderCases

private def back : core.ops.function.FnOnce Unit (bald_input_types.InputSectionId × bald_input_types.InputSectionId) Ordering :=
  ⟨fun _ p => ok (compare (UScalar.val (ty := .U32) p.2.section) (UScalar.val (ty := .U32) p.1.section))⟩
private def names : core.ops.function.Fn Unit (bald_input_types.InputSectionId × bald_input_types.InputSectionId) Ordering :=
  ⟨⟨back,fun _ p => do let o ← back.call_once () p; ok (o,())⟩,back.call_once⟩

/-- Sections 1 to 4 with the default priority twice and then 5 twice. -/
def InitNames : Option (List Nat) :=
  let item (n p : Std.U32) : bald_input_types.InputSectionId × bald_layout_bin_names.InitPriority := (⟨0#u32,n⟩,p)
  let items : Slice _ := .from [item 1#u32 4294967295#u32,item 2#u32 4294967295#u32,item 3#u32 5#u32,item 4#u32 5#u32] (by simp; scalar_tac)
  match (sort_gnu_inits names false items ()).match with
  | .ok out => some (out.val.map fun x => UScalar.val (ty := .U32) x.1.section)
  | _ => none

def InitDefault := InitNames
end ConstructorOrderCases
