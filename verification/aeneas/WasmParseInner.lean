import WasmParseLink
import WasmLinkParseSizes

/-! `parse_inner`: an object from the sections of its file. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Module ObjectFile)
open WasmLink.Parse (Listed isList listOf Stand)
open PartialLoop (bound)
namespace WasmParse
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The tables of `m`, in an object that has no more yet. -/
structure Begun (nm : String) (m : bald_wasm_object_sections.Module) (o : Object) : Prop where
  name_ : o.name = nm
  imports : o.imports = m.imports.functions ∧ o.globals = m.imports.globals ∧ o.tag_imports = m.imports.tags ∧ o.tables = m.imports.tables
  table_types : o.table_types.val = m.imports.table_types.val ++ m.tables.val
  own : o.functions = m.functions ∧ o.tags = m.tags ∧ o.code = m.code
  globals : o.global_types = m.globals.types ∧ o.global_refs = m.globals.references ∧ o.defined_globals = m.globals.chunks
  data : o.data = m.data.chunks ∧ o.data_passive = m.data.passive ∧ o.data_names = m.data.names ∧ o.data_strings = m.data.strings
  custom : o.custom.val = []
  tags : o.discarded_tags.val = List.replicate m.tags.val.length false

theorem relocations_plain (o : Object) (ids : Slice Std.U8) (v : alloc.vec.Vec (Slice Std.U8)) :
    bald_wasm_input_relocs.input_relocs.parse_relocations o ids v false =
      bald_wasm_input_relocs.input_relocs.read_relocations { o with code_ref_funcs := false, custom_type_relocs := false } ids (alloc.vec.Vec.deref v) := by
  unfold bald_wasm_input_relocs.input_relocs.parse_relocations
  dsimp only
  rw [ite_eq_right (by decide : ¬ (false = true))]
  exact Straight.pass rfl _

/-- A step that has refused is not in a run that returned a value. -/
macro "no" run:ident : tactic => `(tactic| (goes $run; cases ok_inj ((passed _).symm.trans $run)))

/-- `x` with what `o` knows of the segments that its code uses by number. -/
def scanned (x o : Object) : Object :=
  let y := { x with runtime_data_segments := o.runtime_data_segments, runtime_element_segments := o.runtime_element_segments }
  { y with code_data_refs := o.code_data_refs, code_element_refs := o.code_element_refs }

theorem extend_ran {T : Type} {v w u : alloc.vec.Vec T} (ran : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v w = ok u) :
    u.val = v.val ++ w.val := by
  unfold alloc.vec.Vec.extend at ran
  obtain ⟨it,start,ran⟩ := bound ran
  cases ok_inj ((show _ = ok w from rfl).symm.trans start)
  refine PartialLoop.returns (fun s => ∃ xs, (core.iter.traits.collect.IntoIteratorVec T).iteratorInst.Yields s.2 xs ∧ s.1.val ++ xs = v.val ++ w.val)
    (fun u => u.val = v.val ++ w.val) ?_ ⟨w.val,core.iter.traits.iterator.Iterator.Yields.ofVec w,rfl⟩ ran
  rintro ⟨out,i⟩ r ⟨xs,yields,all_⟩ run
  unfold alloc.vec.Vec.extendStep at run
  cases yields with
  | nil stop =>
    have run := (Straight.pass stop _).symm.trans run
    cases ok_inj run
    simpa using all_
  | cons step rest =>
    have run := (Straight.pass step _).symm.trans run
    obtain ⟨out',push,run⟩ := bound run
    cases ok_inj run
    exact ⟨_,rest,by rw [PartialLoop.pushed _ push,List.append_assoc]; exact all_⟩

theorem vec_empty {T : Type} {v : alloc.vec.Vec T} (h : alloc.vec.Vec.Insts.CoreDefaultDefault.default T = ok v) : v.val = [] := by
  cases ok_inj h; rfl

theorem default_empty {d : Object} (h : bald_wasm_object.object.Object.Insts.CoreDefaultDefault.default = ok d) : d.custom.val = [] := by
  unfold bald_wasm_object.object.Object.Insts.CoreDefaultDefault.default at h
  repeat obtain ⟨_,_,h⟩ := bound h
  cases ok_inj h
  exact vec_empty ‹_›

/-- The stages in which `parse_inner` makes `o`. -/
theorem inner_steps {nm : String} {b : Slice Std.U8} {frames : bald_wasm_object_sections.Frames} {o : Object}
    (run : parse.parse_inner nm b frames false = ok (.Ok o)) :
    ∃ (m : bald_wasm_object_sections.Module) (o0 o1 o2 o3 o4 : Object) (found : parse.Customs) (link_ : Slice Std.U8) (syms : Slice Symbol) (ad : alloc.vec.Vec Bool),
      bald_wasm_object_sections.module frames = ok (.Ok m) ∧ Begun nm m o0 ∧ parse.customs frames o0 = ok (.Ok found,o1) ∧ found.linking = some link_ ∧
      (∃ names, o2 = { o1 with debug_names := names }) ∧ parse.link link_ (alloc.vec.Vec.deref frames.ids) o2 = ok (.Ok (),o3) ∧
      bald_wasm_input_relocs.input_relocs.read_relocations { o3 with code_ref_funcs := false, custom_type_relocs := false } (alloc.vec.Vec.deref frames.ids)
        (alloc.vec.Vec.deref found.relocations) = ok (.Ok (),o4) ∧
      parse.addressable (alloc.vec.Vec.deref o4.symbols) (alloc.vec.Vec.deref o4.data) = ok (ad,syms) ∧ alloc.vec.Vec.deref o.symbols = syms ∧
      o = scanned { o4 with symbols := o.symbols, elements := o.elements } o := by
  unfold parse.parse_inner at run
  obtain ⟨x,made,run⟩ := bound run
  cases x with | Err e => no run | Ok m =>
  goes run
  obtain ⟨tags_,whole_tags,run⟩ := bound run
  have lost : tags_.val = List.replicate m.tags.val.length false := by
    obtain ⟨v,fill,is,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len m.tags) rfl)
    cases ok_inj (whole_tags.symm.trans fill)
    simpa using is
  obtain ⟨d,fresh_,run⟩ := bound run
  have none_ := default_empty fresh_
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok types =>
  goes run
  obtain ⟨tables_,tables1,run⟩ := bound run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok exports_ =>
  goes run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok elements_ =>
  goes run
  obtain ⟨count_,-,run⟩ := bound run
  dsimp only at run
  obtain ⟨⟨x,o1⟩,customs_,run⟩ := bound run
  cases x with | Err e => no run | Ok found =>
  goes run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok _ =>
  goes run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok names_ =>
  goes run
  obtain ⟨x,link1,run⟩ := bound run
  cases x with | Err e => no run | Ok link_ =>
  goes run
  obtain ⟨⟨x,o3⟩,linked,run⟩ := bound run
  cases x with | Err e => no run | Ok _ =>
  goes run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok _ =>
  goes run
  obtain ⟨⟨x,o4⟩,relocs,run⟩ := bound run
  cases x with | Err e => no run | Ok _ =>
  goes run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok _ =>
  goes run
  obtain ⟨modern,-,run⟩ := bound run
  obtain ⟨back,split_,is_⟩ := deref_mut_ok o4.symbols
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj ((show alloc.vec.Vec.deref_mut o4.symbols = _ from split_) ▸ e)
  obtain ⟨⟨ad,syms⟩,marked,run⟩ := bound run
  obtain ⟨segments_,-,run⟩ := bound run
  goes run
  obtain ⟨⟨passive,_⟩,-,run⟩ := bound run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok bound_ =>
  goes run
  obtain ⟨scan,-,run⟩ := bound run
  have link_eq : found.linking = some link_ := by
    unfold core.option.Option.Insts.AnyhowContextTNever.context at link1
    cases e : found.linking with
    | none => rw [e] at link1; cases ok_inj link1
    | some x => rw [e] at link1; cases ok_inj link1; rfl
  have types_ := extend_ran tables1
  obtain ⟨o0,e0,customs_⟩ : ∃ x, x = _ ∧ parse.customs frames x = ok (.Ok found,o1) := ⟨_,rfl,customs_⟩
  have begun : Begun nm m o0 := by subst e0; exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,types_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,none_,lost⟩
  rw [relocations_plain] at relocs
  by_cases yes : scan = true
  · rw [ite_eq_left yes] at run
    obtain ⟨x,-,run⟩ := bound run
    cases x with | Err e => no run | Ok uses =>
    goes run
    obtain ⟨b_,-,run⟩ := bound run
    obtain ⟨x,-,run⟩ := bound run
    cases x with | Err e => no run | Ok _ =>
    goes run
    cases ok_inj run
    exact ⟨m,o0,o1,_,o3,o4,found,link_,syms,ad,made,begun,customs_,link_eq,⟨names_,rfl⟩,linked,relocs,marked,is_ _,rfl⟩
  · rw [ite_eq_right yes] at run
    cases ok_inj run
    refine ⟨m,o0,o1,_,o3,o4,found,link_,syms,ad,made,begun,customs_,link_eq,⟨names_,rfl⟩,linked,relocs,marked,is_ _,rfl⟩

#print axioms inner_steps

end WasmParse
