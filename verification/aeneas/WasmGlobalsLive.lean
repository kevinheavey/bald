import WasmExportList
import WasmSections

/-! The globals that Bald copies from its inputs. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
open bald_wasm_object.numbering (FinalInputs)
namespace WasmGlobalsLive
variable {σ : Type} [Foreign σ] [Calls σ]

theorem remap_same : @bald_wasm_image_sections.bald_wasm_value_types.remap_value = @_root_.bald_wasm_value_types.remap_value := by
  unfold bald_wasm_image_sections.bald_wasm_value_types.remap_value _root_.bald_wasm_value_types.remap_value
    bald_wasm_image_sections.bald_wasm_value_types.MAX_TYPES _root_.bald_wasm_value_types.MAX_TYPES
  rfl

/-- Without operands, the bytes stay as they are. -/
theorem initializer_plain {I : Type} {it : Aeneas.Std.core.iter.traits.iterator.Iterator I bald_wasm_image_sections.bald_wasm_index_sections.Operand}
    {rows : I} (none_ : it.Yields rows []) {source : Slice Std.U8} {w : alloc.vec.Vec Std.U8}
    (run : bald_wasm_image_sections.bald_wasm_index_sections.initializer it (alloc.vec.Vec.new Std.U8) source rows = ok w) :
    bytes w.val = bytes source.val := by
  cases none_ with | nil next =>
  unfold bald_wasm_image_sections.bald_wasm_index_sections.initializer at run
  obtain ⟨⟨a,k⟩,copy,run⟩ := bind_ok.mp run
  unfold bald_wasm_image_sections.bald_wasm_index_sections.initializer_loop at copy
  rw [loop.eq_def] at copy
  obtain ⟨_,go,rest⟩ := bind_ok.mp copy
  simp only [bald_wasm_image_sections.bald_wasm_index_sections.initializer_loop.body] at go
  rw [next] at go
  obtain ⟨_,e,go⟩ := bind_ok.mp go
  cases same e
  cases same go
  cases same rest
  obtain ⟨part,cut,same_,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨0#usize⟩ source (by simp))
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) source ⟨0#usize⟩ = ok part := cut
  have same_ : part.val = source.val.drop 0 := same_
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same (cut.symm.trans e)
  obtain ⟨v,put,is⟩ := Puts.extend (alloc.vec.Vec.new Std.U8) part (by simp [same_])
  cases same (put.symm.trans run)
  simpa [same_] using is

/-- `g` is global `r` of the inputs: its type with this module's numbers, and its initial value. That has the bytes of the input, with
relocations applied, unless it names a function, a global or a type. -/
def Copied (p : bald_wasm_patch.Patcher) (offsets : bald_wasm_compress.compress.locations.Locations) (r : Ref) (g : Global) : Prop :=
  ∃ objects o ty rows row source patched refs,
    FinalInputs.objects p.inputs = ok objects ∧ objects.val[r.1.val]? = some o ∧ o.global_types.val[r.2.val]? = some ty ∧
    FinalInputs.rows p.inputs = ok rows ∧ rows.val[r.1.val]? = some row ∧
    bald_wasm_value_types.remap_value ty (alloc.vec.Vec.deref row) = ok (.Ok g.1) ∧
    bald_wasm_patch.Patcher.global p r.1 r.2 = ok source ∧ bald_wasm_patch.PatchSource.patch source offsets = ok (.Ok patched) ∧
    o.global_refs.val[r.2.val]? = some refs ∧ (refs.val = [] → bytes g.2.val = bytes patched.val)

theorem copy_exact {p offsets r g} (run : globals.copy r offsets p = ok (.Ok g)) : Copied p offsets r g := by
  obtain ⟨oi,gi⟩ := r
  unfold globals.copy at run
  obtain ⟨init,made,run⟩ := bind_ok.mp run
  ask init as ⟨init⟩ from run
  obtain ⟨objects,hobjects,run⟩ := bind_ok.mp run
  obtain ⟨o,ho,run⟩ := bind_ok.mp run
  obtain ⟨ty,hty,run⟩ := bind_ok.mp run
  obtain ⟨rows,hrows,run⟩ := bind_ok.mp run
  obtain ⟨row,hrow,run⟩ := bind_ok.mp run
  obtain ⟨new,hnew,run⟩ := bind_ok.mp run
  ask new as ⟨new⟩ from run
  cases same run
  unfold globals.initializer at made
  obtain ⟨objects',hobjects',made⟩ := bind_ok.mp made
  cases same (hobjects.symm.trans hobjects')
  obtain ⟨o',ho',made⟩ := bind_ok.mp made
  cases same (ho.symm.trans ho')
  obtain ⟨source,hsource,made⟩ := bind_ok.mp made
  obtain ⟨patched,hpatched,made⟩ := bind_ok.mp made
  ask patched as ⟨patched⟩ from made
  obtain ⟨_,_,made⟩ := bind_ok.mp made
  obtain ⟨_,_,made⟩ := bind_ok.mp made
  obtain ⟨_,_,made⟩ := bind_ok.mp made
  obtain ⟨_,_,made⟩ := bind_ok.mp made
  obtain ⟨_,_,made⟩ := bind_ok.mp made
  obtain ⟨refs,hrefs,made⟩ := bind_ok.mp made
  obtain ⟨it,hit,made⟩ := bind_ok.mp made
  obtain ⟨⟨operands,early⟩,hoperands,made⟩ := bind_ok.mp made
  refine ⟨_,_,_,_,_,_,_,_,hobjects,at_vec ho,at_vec hty,hrows,at_slice hrow,remap_same ▸ hnew,hsource,hpatched,at_vec hrefs,fun none_ => ?_⟩
  cases same hit
  unfold globals.initializer_loop at hoperands
  rw [loop.eq_def] at hoperands
  obtain ⟨_,next⟩ := slice_nil (i := ⟨alloc.vec.Vec.deref refs,0⟩) (by simp [alloc.vec.Vec.deref,none_])
  obtain ⟨_,go,rest⟩ := bind_ok.mp hoperands
  simp only [globals.initializer_loop.body] at go
  rw [next] at go
  obtain ⟨_,e,go⟩ := bind_ok.mp go
  cases same e
  cases same go
  cases same rest
  obtain ⟨ii,start,made⟩ := bind_ok.mp made
  obtain ⟨out,wrote,made⟩ := bind_ok.mp made
  cases same made
  cases same start
  have := initializer_plain (core.iter.traits.iterator.Iterator.Yields.ofVec _) wrote
  simpa [alloc.vec.Vec.deref] using this

theorem live_exact {gl : Slice Ref} {offsets p} {gs gs' : alloc.vec.Vec Global}
    (run : bald_wasm_image_sections.globals.live gl offsets p gs = ok (.Ok (),gs')) :
    ∃ new, gs'.val = gs.val ++ new ∧ List.Forall₂ (Copied p offsets) gl.val new := by
  unfold bald_wasm_image_sections.globals.live at run
  obtain ⟨j,begin,run⟩ := bind_ok.mp run
  cases same begin
  unfold bald_wasm_image_sections.globals.live_loop at run
  refine walk (view := fun v : core.slice.iter.Iter Ref => v.slice.val.drop v.i)
    (fun gl (b : alloc.vec.Vec Global) (x : core.result.Result Unit anyhow.Error × alloc.vec.Vec Global) =>
      x.1 = .Ok () → ∃ new, x.2.val = b.val ++ new ∧ List.Forall₂ (Copied p offsets) gl new)
    ?_ ?_ _ _ _ _ rfl run rfl
  · intro j b x here go
    obtain ⟨_,next⟩ := slice_nil here
    unfold bald_wasm_image_sections.globals.live_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    exact ⟨_,rfl,fun _ => ⟨[],by simp,.nil⟩⟩
  · rintro j b x r ts here go
    obtain ⟨_,next,left⟩ := slice_cons here
    unfold bald_wasm_image_sections.globals.live_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨g,made,go⟩ := bind_ok.mp go
    cases g with
    | Err =>
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      obtain ⟨_,rfl⟩ := refused e
      cases same go
      exact .inl ⟨_,rfl,by simp⟩
    | Ok g =>
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨w,push,go⟩ := bind_ok.mp go
      cases same go
      refine .inr ⟨_,_,rfl,left,fun x rest ok_ => ?_⟩
      obtain ⟨new,all,each⟩ := rest ok_
      exact ⟨g :: new,by rw [all,push_vec push]; simp,.cons (copy_exact made) each⟩

#print axioms live_exact
end WasmGlobalsLive
