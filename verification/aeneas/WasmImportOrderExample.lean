import WasmImportOrder
import PartialLoop

/-! An imported function that stands behind two imported tags. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_import_names ParseRun
namespace WasmImportOrderExample

def functions : Slice WasmImportOrder.Rank := .from [some (5#usize,0#usize)] (by simp; scalar_tac)
def tags : Slice WasmImportOrder.Rank := .from [some (0#usize,0#usize),some (1#usize,0#usize)] (by simp; scalar_tac)

theorem plus_one {x y : Std.Usize} (h : y.val = x.val+1) : x + 1#usize = ok y ∧ lift (Std.Usize.wrapping_add x 1#usize) = ok y := by
  obtain ⟨z,a,b,c⟩ := Straight.plusSize x 1#usize (by rw [show (1#usize).val = 1 from rfl,← h]; have := y.hBounds; scalar_tac)
  obtain rfl : z = y := UScalar.eq_of_val_eq (c.trans h.symm)
  exact ⟨a,congrArg ok b⟩

theorem push {α : Type} {v w : alloc.vec.Vec α} {y : α} (few : v.val.length < 100) (is : w.val = v.val ++ [y]) : alloc.vec.Vec.push v y = ok w := by
  have room : v.val.length < Std.U32.max := by scalar_tac
  obtain ⟨u,run⟩ : ∃ u, alloc.vec.Vec.push v y = ok u := by
    unfold alloc.vec.Vec.push
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      simp at no
      omega
  rw [run]
  exact congrArg ok ((alloc.vec.Vec.eq_iff _ _).mpr ((PartialLoop.pushed _ run).trans is.symm))

def order (l : List (Std.U8 × Std.U32)) (few : l.length < 100) : WasmImportOrder.Order := .from l (by scalar_tac)

theorem indexed {α : Type} {v : Slice α} {i : Std.Usize} {y : α} (h : v.val[i.val]? = some y) : Slice.index_usize v i = ok y := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,h]

theorem narrow {x : Std.Usize} {y : Std.U32} (h : y.val = x.val) : lift (UScalar.cast .U32 x) = ok y := by
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.cast_val_eq,h]
  exact Nat.mod_eq_of_lt (by have := y.hBounds; simpa [← h] using this)

theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {u v : α} {w : β} (one : body u = ok (cont v)) (rest : loop body v = ok w) : loop body u = ok w := by
  rw [loop.eq_def]
  exact bind_ok.mpr ⟨_,one,rest⟩

theorem over {α β : Type} {body : α → Result (ControlFlow α β)} {u : α} {w : β} (one : body u = ok (done w)) : loop body u = ok w := by
  rw [loop.eq_def]
  exact bind_ok.mpr ⟨_,one,rfl⟩

theorem lens : (Slice.len functions).val = 1 ∧ (Slice.len tags).val = 2 := by simp [functions,tags]

/-- The function's rank is behind that of either tag. -/
theorem behind {t k : Std.Usize} (low : k.val < 5) : type_import_order.function_first (0#usize,some (5#usize,0#usize)) (t,some (k,0#usize)) = ok false := by
  refine bind_ok.mpr ⟨(1#i32,5#usize,0#usize),rfl,bind_ok.mpr ⟨(1#i32,k,0#usize),rfl,?_⟩⟩
  have more : compare (5 : Nat) k.val = .gt := Nat.compare_eq_gt.mpr low
  exact bind_ok.mpr ⟨some .eq,rfl,bind_ok.mpr ⟨some .gt,congrArg (fun o => ok (some o)) more,rfl⟩⟩

/-- A tag whose rank is lower goes first. -/
theorem tag_step {v w : WasmImportOrder.Order} {t t' : Std.Usize} {n : Std.U32} {rank : Std.Usize × Std.Usize} (less : t.val < 2) (few : v.val.length < 100)
    (there : tags.val[t.val]? = some (some rank)) (low : type_import_order.function_first (0#usize,some (5#usize,0#usize)) (t,some rank) = ok false)
    (number : n.val = t.val) (next : t'.val = t.val+1) (is : w.val = v.val ++ [(4#u8,n)]) :
    type_import_order.merge_loop.body functions tags v 0#usize t = ok (cont (w,0#usize,t')) := by
  have some_ : 0#usize < Slice.len functions := by change 0 < (Slice.len functions).val; rw [lens.1]; decide
  have more : ¬t = Slice.len tags := fun h => by rw [h,lens.2] at less; omega
  refine (ite_eq_left some_).trans ((ite_eq_right more).trans ((ite_eq_left some_).trans ?_))
  exact bind_ok.mpr ⟨_,indexed rfl,bind_ok.mpr ⟨_,indexed there,bind_ok.mpr ⟨_,low,bind_ok.mpr ⟨_,narrow number,bind_ok.mpr ⟨_,push few is,
    bind_ok.mpr ⟨_,by first | exact (plus_one next).1 | exact (plus_one next).2,rfl⟩⟩⟩⟩⟩⟩

theorem ran : type_import_order.merge functions tags = ok (order [(4#u8,0#u32),(4#u8,1#u32),(0#u8,0#u32)] (by decide)) := by
  have capacity : ∃ c, (Slice.len functions + Slice.len tags = ok c) ∧ lift (Std.Usize.wrapping_add (Slice.len functions) (Slice.len tags)) = ok c := by
    obtain ⟨z,a,b,_⟩ := Straight.plusSize (Slice.len functions) (Slice.len tags) (by rw [lens.1,lens.2]; scalar_tac)
    exact ⟨z,a,congrArg ok b⟩
  obtain ⟨c,checked,wraps⟩ := capacity
  refine bind_ok.mpr ⟨c,by first | exact checked | exact wraps,?_⟩
  refine again (tag_step (w := order [(4#u8,0#u32)] (by decide)) (t := 0#usize) (t' := 1#usize) (n := 0#u32) (by decide) (show 0 < 100 by decide) rfl (behind (by decide)) rfl rfl (by simp [order,alloc.vec.Vec.with_capacity])) ?_
  refine again (tag_step (w := order [(4#u8,0#u32),(4#u8,1#u32)] (by decide)) (t := 1#usize) (t' := 2#usize) (n := 1#u32) (by decide) (by decide) rfl (behind (by decide)) rfl rfl rfl) ?_
  have end_ : 2#usize = Slice.len tags := UScalar.eq_of_val_eq lens.2.symm
  have some_ : 0#usize < Slice.len functions := by change 0 < (Slice.len functions).val; rw [lens.1]; decide
  refine again (v := (order [(4#u8,0#u32),(4#u8,1#u32),(0#u8,0#u32)] (by decide),1#usize,2#usize)) ((ite_eq_left some_).trans ((ite_eq_left end_).trans ?_)) (over ?_)
  · exact bind_ok.mpr ⟨_,narrow (y := 0#u32) rfl,bind_ok.mpr ⟨_,push (by decide) rfl,
      bind_ok.mpr ⟨_,by first | exact (plus_one (y := 1#usize) rfl).1 | exact (plus_one (y := 1#usize) rfl).2,rfl⟩⟩⟩
  · have none_ : ¬1#usize < Slice.len functions := by change ¬1 < (Slice.len functions).val; rw [lens.1]; decide
    have none' : ¬2#usize < Slice.len tags := by change ¬2 < (Slice.len tags).val; rw [lens.2]; decide
    exact (ite_eq_right none_).trans (ite_eq_right none')

/-- The function and both tags are there once, and the tags in their order. -/
theorem ordered : WasmImportOrder.Has [(4#u8,0#u32),(4#u8,1#u32),(0#u8,0#u32)] 1 2 :=
  WasmImportOrder.merge_ok (fs := functions) (ts := tags) (by simp [functions,tags]) ran

#print axioms ordered
end WasmImportOrderExample
