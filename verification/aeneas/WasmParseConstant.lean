import WasmParseSections

/-! The first values of globals. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink.Parse (located located_ok)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Globals -/

/-- The type, first value and indices of each global. -/
structure GlobalsHeld (o : bald_wasm_object_sections.Globals) (ws : List (Nat × WasmLink.Global)) : Prop where
  types : List.Forall₂ (fun t w => WasmValues.global t = w.2.type) o.types.val ws
  indices : List.Forall₂ (fun l w => Indexed l.val w.2.init) o.references.val ws
  chunks : List.Forall₂ (fun c w => Fresh c w.1 w.2.init) o.chunks.val ws

theorem global_split {b : ByteArray} {p q : Nat} {w : Nat × WasmLink.Global} (h : located WasmLink.Tables.globalEntry.get (·.init) b p = .ok (w,q)) :
    (WasmLink.Tables.globalType.get >>= fun t => WasmLink.Tables.expr.get >>= fun e => (Pure.pure (t,e) : Get _)) b p = .ok ((w.2.type,w.2.init),q) ∧
      w.1 = q-w.2.init.size := by
  obtain ⟨start,g⟩ := w
  obtain ⟨read,rfl⟩ := located_ok h
  refine ⟨?_,rfl⟩
  obtain ⟨v,q1,h1,h2⟩ := WasmLink.Parse.get_bind.1 read
  cases h2
  exact h1

theorem globals_read (r : Reader) (short : r.bytes.val.length < 2^32) :
    Meets r (WasmLink.vec (located WasmLink.Tables.globalEntry.get (·.init))) (Gives fun o ws => GlobalsHeld o ws.toList) Fails
      (bald_wasm_object_sections.globals r) := by
  unfold bald_wasm_object_sections.globals
  refine Meets.bind (g := Codec.u32.get) (f := fun n => (located WasmLink.Tables.globalEntry.get (·.init)).many n #[]) (u32_reads r).meets ?_ (by quits)
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  have empty : bald_wasm_object_sections.Globals.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))
  refine Meets.as ?_ (Straight.pass empty _)
  have run := loop_meets (g := located WasmLink.Tables.globalEntry.get (·.init))
    (step := fun (iter1,s1,v3,v4,v5) => bald_wasm_object_sections.globals_loop.body iter1 s1 v3 v4 v5)
    (st := fun (lo : Std.U32) (r : Reader) (o : bald_wasm_object_sections.Globals) =>
      ((⟨lo,n⟩ : core.ops.range.Range Std.U32),r,o.types,o.references,o.chunks))
    (fun x => x.val) n.val (fun o r => ((.Ok o,r) : Answer bald_wasm_object_sections.Globals × Reader))
    (fun found o r' => GlobalsHeld o found ∧ r'.bytes = r1.bytes) (bad := Fails) ?_ ?_ n.val 0#u32 #[]
    ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ r1 (by simp) (by simp) ⟨⟨by simp,by simp,by simp⟩,rfl⟩
  · intro w q read
    obtain ⟨x,run,⟨r',e1,e2,o,rfl,-,held,-⟩ | no⟩ := run w q read
    · exact ⟨_,run,.inl ⟨r',e1,e2,o,rfl,held⟩⟩
    · exact ⟨_,run,.inr no⟩
  · intro lo found o r2 lt len ⟨held,same'⟩
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    have few := small32 n
    beta_reduce
    unfold bald_wasm_object_sections.globals_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.weaken' (g := do
      let t ← WasmLink.Tables.globalType.get
      let e ← WasmLink.Tables.expr.get
      return (t,e)) (good := fun x r' w => ∃ j s', x = ControlFlow.cont ((⟨j,n⟩ : core.ops.range.Range Std.U32),r',s'.types,s'.references,s'.chunks) ∧ j.val = lo.val+1 ∧
        GlobalsHeld s' (found ++ [(r'.pos.val-w.2.size,⟨w.1,w.2⟩)]) ∧ r'.bytes = r1.bytes) ?_ (fun w q h => by
          obtain ⟨h1,h2⟩ := global_split h
          refine ⟨_,h1,fun x r' at_ ⟨j,s',e,jv,held,same⟩ => ⟨j,s',e,jv,?_,same⟩⟩
          rw [at_,← h2] at held; exact held)
    gets (global_meets r2) with t r3 wt same3 ist
    have l1 := held.types.length_eq
    have l2 := held.indices.length_eq
    have l3 := held.chunks.length_eq
    obtain ⟨v1,p1,h1⟩ := pushes o.types t (by omega)
    refine Meets.as ?_ (Straight.pass p1 _)
    refine Meets.then (expression_meets r3) ?_ (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r4 e same4 ⟨l,rfl,indexed,on,inside,rfl⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    obtain ⟨v2,p2,h2⟩ := pushes o.references l (by omega)
    refine Meets.as ?_ (Straight.pass p2 _)
    obtain ⟨s,cut,is⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) r4.bytes ⟨r3.pos,r4.pos⟩ = ok s ∧
        s.val = (r3.bytes.val.take r4.pos.val).drop r3.pos.val := by
      obtain ⟨s,run,is,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨r3.pos,r4.pos⟩ r4.bytes
        (Nat.le_of_lt on) (by rw [same4]; exact inside))
      exact ⟨s,run,by rw [is,same4]; simp [List.slice,List.drop_take]⟩
    refine Meets.as ?_ (Straight.pass cut _)
    refine Meets.as ?_ (Straight.pass rfl _)
    have made : bald_wasm_object.object.Chunk.new s (UScalar.cast .U32 r3.pos) =
        ok ⟨s,UScalar.cast .U32 r3.pos,0#u8,false,{ start := 0#usize, «end» := 0#usize },false,false,false⟩ := Straight.pass rfl _
    refine Meets.as ?_ (Straight.pass made _)
    obtain ⟨v3,p3,h3⟩ := pushes o.chunks ⟨s,UScalar.cast .U32 r3.pos,0#u8,false,{ start := 0#usize, «end» := 0#usize },false,false,false⟩ (by omega)
    refine (Meets.pure ?_).as (Straight.pass p3 _)
    have size : ((input r3).extract r3.pos.val r4.pos.val).size = r4.pos.val-r3.pos.val := by rw [ByteArray.size_extract,size_input]; omega
    have at_ : (UScalar.cast .U32 r3.pos).val = r3.pos.val := u32_cast _ (by rw [same3,same',same] at inside; omega)
    refine ⟨j,⟨v1,v2,v3⟩,rfl,jv,⟨?_,?_,?_⟩,by rw [same4,same3,same']⟩
    · simp only [h1]; exact List.rel_append held.types (.cons ist .nil)
    · simp only [h2]; exact List.rel_append held.indices (.cons indexed .nil)
    · simp only [h3]
      refine List.rel_append held.chunks (.cons ⟨rfl,?_,?_⟩ .nil)
      · simp only [size,at_]; omega
      · rw [is,input,extract_bytes]
  · intro lo o r h
    beta_reduce
    unfold bald_wasm_object_sections.globals_loop.body
    exact Straight.pass (next32_none lo n h) _

#print axioms globals_read
end WasmParse
