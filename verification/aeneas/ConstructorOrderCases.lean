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
private def fn {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B where
  FnMutInst := ⟨⟨fun _ a => ok (f a)⟩,fun _ a => ok (f a,())⟩
  call := fun _ a => ok (f a)

/-- Four inputs. Section 7 gets the second, section 9 the first and the third, and the last is in neither. The priority is the number of the input. -/
def ConstructorLists : Option (List (List Nat)) :=
  let home (i : bald_input_types.InputSectionId) : Option Std.U32 :=
    if i.section = 2#u32 then some 7#u32 else if i.section = 4#u32 then some 8#u32 else some 9#u32
  let rank (e : bald_input_types.InputSectionId × Std.U32) : bald_layout_bin_names.InitPriority := e.1.section
  let inputs := Slice.from [⟨0#u32,1#u32⟩,⟨0#u32,2#u32⟩,⟨0#u32,3#u32⟩,⟨0#u32,4#u32⟩] (by simp; scalar_tac)
  let none : alloc.vec.Vec (bald_input_types.InputSectionId × bald_layout_bin_names.InitPriority) := alloc.vec.Vec.new _
  match (add_inputs (fn home) (fn rank) (Slice.from [none,none] (by simp; scalar_tac)) (Slice.from [7#u32,9#u32] (by simp; scalar_tac)) inputs () ()).match with
  | .ok out => some (out.val.map fun l => l.val.map fun e => let p : Std.U32 := e.2; p.val)
  | _ => .none

end ConstructorOrderCases
