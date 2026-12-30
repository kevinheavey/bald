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
