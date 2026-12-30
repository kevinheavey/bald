import OrdinaryOrder
import OrdinaryOrderCases
import NoteRanks

/-! The link of `OrdinaryOrderCases` has the order of `arrange`, and the closure for the ranks of its notes returns. -/
open Aeneas Aeneas.Std Result bald_layout_assign_section_order
open OrdinaryOrderCases
namespace OrdinaryOrderExample

theorem plain (now : Bool) : OrdinaryOrder.Plain (options false now) where
  gnu := rfl
  script := rfl
  starts := Slice.from_val _ _
  order := Slice.from_val _ _
  ldata := rfl
  rodata := by simp [OrdinaryOrder.joins,options,OrdinaryOrderCases.control]
  headers := rfl

theorem ordered (now : Bool) : ∃ outs', order_sections () (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (options false now)
    (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) = ok (.Ok (⟨.from [1#u32] (by simp; scalar_tac)⟩,alloc.vec.Vec.new Std.I64,none),outs') := by
  obtain ⟨outs',-,all_⟩ := OrdinaryOrder.sections_route () (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (options false now)
    (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) rfl (plain now)
  exact ⟨outs',all_ _ _ rfl⟩

/-- A file whose first and third inputs are in output section 2 and whose second one is in section 0. -/
def place (id : Std.U32) : bald_layout_placement.Placement := { out_sec := ~~~id, offset := 0#u64 }
def placements : Slice (Slice bald_layout_placement.Placement) := .from [.from [place 2#u32,place 0#u32,place 2#u32] (by simp; scalar_tac)] (by simp; scalar_tac)

theorem listed : placements.val.flatMap (·.val) = [place 2#u32,place 0#u32,place 2#u32] := by
  rw [placements,Slice.from_val]; simp

theorem ranks : ∃ v, (ordinary.order.closure.Insts.CoreOpsFunctionFnOnceTupleVecUsize (σ := Unit)).call_once (3#usize,placements,.from [] (by scalar_tac)) () = ok v := by
  refine NoteRanks.closure_ranked 3#usize placements _ ?_
  rw [listed,Slice.from_val]
  refine ⟨by decide +kernel,?_,by simp; scalar_tac⟩
  simp only [List.forall_mem_cons]
  refine ⟨?_,?_,?_,by simp⟩ <;> rintro id is <;> obtain rfl := Option.some.inj is <;> decide +kernel

#print axioms ordered
#print axioms ranks
end OrdinaryOrderExample
