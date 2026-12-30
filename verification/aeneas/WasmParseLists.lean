import WasmParseMeets
import WasmParseLoop

/-! The sections of an object that are plain lists. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem next32_none (lo hi : Std.U32) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,h]

theorem next32_some (lo hi : Std.U32) (h : lo.val < hi.val) :
    ∃ j : Std.U32, core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) ∧ j.val = lo.val + 1 := by
  have small : lo.val < Std.U32.max := by scalar_tac
  refine ⟨UScalar.ofNatCore (ty := .U32) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt),?_,rfl⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]

theorem small32 (v : Std.U32) : v.val ≤ Std.Usize.max := by
  have := v.hBounds
  rcases Std.Usize.bounds_eq with h | h <;> scalar_tac

/-- `?` on a method of the reader, as `takes`, for a file that the Lean linker accepts. -/
macro "gets" h:term " with " v:ident r:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine Meets.bind $h ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
  intro $v $r $w $same $is
  refine Meets.as ?_ (Straight.pass rfl _)
  try dsimp only))

/-- The same outside a loop. -/
macro "gets_last" h:term " with " v:ident r:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine Meets.bind $h ?_ (by quits)
  intro $v $r $w $same $is
  refine Meets.as ?_ (Straight.pass rfl _)
  try dsimp only))

/-- A last step with something to do after it. -/
theorem Meets.whole {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ}
    (h : Meets r (g >>= fun x => Pure.pure x) good bad run) : Meets r g good bad run :=
  fun w q read => h w q (WasmLink.Parse.get_bind.2 ⟨w,q,read,rfl⟩)

/-- **A loop that pushes one thing for each value of a list.** -/
theorem vec_meets {α β ι : Type} {g : Get α} {same : β → α → Prop} (number : ι → Nat) {hi : ι} (few : number hi ≤ Std.Usize.max)
    {step : core.ops.range.Range ι × Reader × alloc.vec.Vec β →
      Result (ControlFlow (core.ops.range.Range ι × Reader × alloc.vec.Vec β) (Answer (alloc.vec.Vec β) × Reader))}
    (r0 : Reader)
    (turn : ∀ lo r v, number lo < number hi → v.val.length < Std.Usize.max → r.bytes = r0.bytes → Meets r g
      (fun x r' w => ∃ j v' b, x = ControlFlow.cont (⟨j,hi⟩,r',v') ∧ number j = number lo + 1 ∧ v'.val = v.val ++ [b] ∧ same b w)
      (fun x => ∃ y, x = ControlFlow.done y ∧ Fails y) (step (⟨lo,hi⟩,r,v)))
    (last : ∀ lo r v, ¬ number lo < number hi → step (⟨lo,hi⟩,r,v) = ok (.done (.Ok v,r))) (lo : ι) (zero : number lo = 0)
    (v : alloc.vec.Vec β) (empty : v.val = []) :
    Meets r0 (g.many (number hi) #[]) (Gives fun v (ws : Array α) => List.Forall₂ same v.val ws.toList) Fails (loop step (⟨lo,hi⟩,r0,v)) := by
  have := loop_meets (fun lo r (v : alloc.vec.Vec β) => (⟨lo,hi⟩,r,v)) number (number hi) (fun v r => (.Ok v,r))
    (fun found v r => List.Forall₂ same v.val found ∧ r.bytes = r0.bytes) (bad := Fails) (g := g) (step := step)
    (fun lo found v r lt len inv => by
      intro w q read
      obtain ⟨x,run,⟨r',a,b,j,v',y,rfl,jv,push,is⟩ | no⟩ := turn lo r v lt (by rw [inv.1.length_eq]; omega) inv.2 w q read
      · exact ⟨_,run,.inl ⟨r',a,b,j,v',rfl,jv,by rw [push]; exact List.rel_append inv.1 (.cons is .nil),a.trans inv.2⟩⟩
      · exact ⟨_,run,.inr no⟩)
    (fun lo v r h => last lo r v h) (number hi) lo #[] v r0 (by omega) (by simp [zero]) ⟨by rw [empty]; exact .nil,rfl⟩
  intro w q read
  obtain ⟨x,run,⟨r',a,b,v',rfl,-,is,-⟩ | no⟩ := this w q read
  · exact ⟨_,run,.inl ⟨r',a,b,v',rfl,is⟩⟩
  · exact ⟨_,run,.inr no⟩

theorem pushes {β : Type} (v : alloc.vec.Vec β) (b : β) (room : v.val.length < Std.Usize.max) :
    ∃ v', alloc.vec.Vec.push v b = ok v' ∧ v'.val = v.val ++ [b] := by
  obtain ⟨v',run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v b (by omega))
  exact ⟨v',run,by rw [is]⟩

/-- A count, after which the reader is still within its bytes. -/
theorem count_meets (r : Reader) : Meets r Codec.u32.get
    (fun x r' w => ∃ v, x = (.Ok v,r') ∧ v.val = w ∧ r'.pos.val ≤ (Slice.len r'.bytes).val) Fails (bald_wasm_binary.binary.Reader.u32 r) := by
  intro w q read
  obtain ⟨x,run,⟨r',same,at_,v,e,is⟩ | no⟩ := (u32_reads r).meets w q read
  · refine ⟨x,run,.inl ⟨r',same,at_,v,e,is,?_⟩⟩
    have := u32_end read
    rw [size_input,← same,← at_] at this
    simpa using this
  · exact ⟨x,run,.inr no⟩

/-- The types of the functions. -/
theorem functions_read (r : Reader) :
    Meets r Codec.u32.vec.get (Gives fun v (ws : Array Nat) => List.Forall₂ Same v.val ws.toList) Fails (bald_wasm_object_sections.functions r) := by
  unfold bald_wasm_object_sections.functions
  refine Meets.then (g := Codec.u32.get) (f := fun n => Codec.u32.get.many n #[]) (count_meets r) ?_ (by rintro _ ⟨e,s,rfl⟩; revert e s; quits)
  rintro _ r1 _ same ⟨n,rfl,rfl,stop⟩
  obtain ⟨a,sub,wsub,-⟩ := Straight.minusSize _ _ stop
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass rfl _)
  first
    | refine Meets.as ?_ (Straight.pass sub _)
    | refine Meets.as ?_ (Straight.pass (congrArg ok wsub) _)
  refine Meets.as ?_ (Straight.pass rfl _)
  rw [← index_val n]
  refine vec_meets (fun x : Std.Usize => x.val) (by have := (UScalar.cast .Usize n).hBounds; scalar_tac) r1 ?_ ?_ 0#usize rfl _ rfl
  · intro lo r v lt room _
    obtain ⟨j,next,jv⟩ := next_some lo (UScalar.cast .Usize n) lt
    unfold bald_wasm_object_sections.functions_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.whole (g := Codec.u32.get) ?_
    gets (u32_reads r).meets with a r1 wa same1 isa
    obtain ⟨v',push,pv⟩ := pushes v a room
    exact (Meets.pure ⟨j,v',_,rfl,jv,pv,isa⟩).as (Straight.pass push _)
  · intro lo r v h
    unfold bald_wasm_object_sections.functions_loop.body
    exact Straight.pass (next_none lo _ h) _

theorem tags_read (r : Reader) :
    Meets r WasmLink.Tables.tagType.vec.get (Gives fun v (ws : Array Nat) => List.Forall₂ Same v.val ws.toList) Fails (bald_wasm_object_sections.tags r) := by
  unfold bald_wasm_object_sections.tags
  refine Meets.bind (g := Codec.u32.get) (f := fun n => WasmLink.Tables.tagType.get.many n #[]) (u32_reads r).meets ?_ (by quits)
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  refine vec_meets (fun x : Std.U32 => x.val) (small32 n) r1 ?_ ?_ 0#u32 rfl _ (by simp)
  · intro lo r v lt room _
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    unfold bald_wasm_object_sections.tags_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    change Meets r (Get.byte >>= fun c => (match c with | 0 => Codec.u32 | _ => .none "unsupported tag attribute" : Codec Nat).get) _ _ _
    gets (byte_reads r).meets with k r1 w same1 is1
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    subst is1
    by_cases zero : k = 0#u8
    · subst zero
      refine Meets.whole (g := Codec.u32.get) ?_
      gets (u32_reads r1).meets with a r2 wa same2 isa
      obtain ⟨v',push,pv⟩ := pushes v a room
      exact (Meets.pure ⟨j,v',_,rfl,jv,pv,isa⟩).as (Straight.pass push _)
    · have : raw k ≠ 0 := fun e => zero (raw_inj (b := 0#u8) e)
      split
      · contradiction
      · exact Meets.fail
  · intro lo r v h
    unfold bald_wasm_object_sections.tags_loop.body
    exact Straight.pass (next32_none lo n h) _

theorem constructors_read (r : Reader) :
    Meets r (WasmLink.vec (do return (← Codec.u32.get,← Codec.u32.get)))
      (Gives fun v (ws : Array (Nat × Nat)) => List.Forall₂ (fun x w => x.1.val = w.1 ∧ x.2.val = w.2) v.val ws.toList) Fails (bald_wasm_object_sections.constructors r) := by
  unfold bald_wasm_object_sections.constructors
  refine Meets.bind (g := Codec.u32.get) (f := fun n => Get.many (do return (← Codec.u32.get,← Codec.u32.get)) n #[]) (u32_reads r).meets ?_ (by quits)
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  refine vec_meets (fun x : Std.U32 => x.val) (small32 n) r1 ?_ ?_ 0#u32 rfl _ (by simp)
  · intro lo r v lt room _
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    unfold bald_wasm_object_sections.constructors_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    gets (u32_reads r).meets with a r1 wa same1 isa
    gets (u32_reads r1).meets with b r2 wb same2 isb
    refine Meets.as ?_ (Straight.pass rfl _)
    obtain ⟨v',push,pv⟩ := pushes v (a,UScalar.cast .Usize b) room
    exact (Meets.pure ⟨j,v',_,rfl,jv,pv,isa,(index_val b).trans isb⟩).as (Straight.pass push _)
  · intro lo r v h
    unfold bald_wasm_object_sections.constructors_loop.body
    exact Straight.pass (next32_none lo n h) _

#print axioms functions_read
#print axioms tags_read
#print axioms constructors_read
end WasmParse
