import MachoRelocLookups
import IteratorStream

/-! Whether Bald takes a symbol for a thread-local variable, when a relocation needs one that has no cell. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocThreads
open MachoTargets (Def Entry type shared weak lookup lookup_is Has glue)
open MachoKnown MachoRelocLookups MachoRelocSites
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : MachoTargets.Object} {i : Std.U32} {y : Entry} {id : bald_macho_names.NameId}

/-- The definition is in a section of descriptors. A common symbol, which is known by its address, is in one if the output section is. -/
def Threaded (C : RelocContext) : Def → Prop
  | .Section o k _ => ∃ s, Has (targets C) o.val k.val s ∧ s.flags.val % 256 = 0x13
  | .Common a => ∃ s ∈ C.out_secs.val.find? (fun s => decide (s.addr.val ≤ a.val ∧ a.val - s.addr.val < s.extent.size.val)), s.flags.val % 256 = 0x13
  | .Absolute _ => False

theorem flags_is (f : Std.U32) : (f &&& bald_macho_types.SECTION_TYPE).val = f.val % 256 := by
  rw [bald_macho_types.SECTION_TYPE]
  change (f.bv &&& 255#32).toNat = f.bv.toNat % 256
  rw [BitVec.toNat_and,show (255#32).toNat = 2^8 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

private theorem same_is (k : Option Std.U32) :
    core.option.PartialEqOption.eq core.cmp.PartialEqU32 k (some bald_macho_types.S_THREAD_LOCAL_VARIABLES) = ok (decide (∃ t ∈ k, t.val = 0x13)) := by
  cases k with
  | none => simp [core.option.PartialEqOption.eq]
  | some t =>
    have : (t = bald_macho_types.S_THREAD_LOCAL_VARIABLES) ↔ t.val = 0x13 := by
      rw [bald_macho_types.S_THREAD_LOCAL_VARIABLES]
      exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    simp [core.option.PartialEqOption.eq,core.cmp.PartialEqU32,← this]

theorem threaded_is (d : Def) (has : ∀ o k v, d = .Section o k v → ∃ s, Has (targets C) o.val k.val s) :
    ∃ b, RelocContext.is_tlv_definition C d = ok b ∧ (b = true ↔ Threaded C d) := by
  cases d with
  | Absolute a =>
    refine ⟨_,by simp only [RelocContext.is_tlv_definition,bind_ok,same_is]; rfl,?_⟩
    simp [Threaded]
  | «Section» o k v =>
    obtain ⟨s,x,object,sect⟩ := has o k v rfl
    obtain ⟨t,run,vt⟩ := MachoTargets.type_is s
    have object' : C.objects.val[o.val]? = some x := object
    have sect' := sect
    rw [← MachoTargets.wide] at object' sect'
    refine ⟨_,by simp only [RelocContext.is_tlv_definition,bald_macho_ids.ObjectId.index,bind_ok,MachoTargets.at_slice object',
      bald_macho_ids.InputSectionId.index,MachoTargets.at_vec sect',run,same_is]; rfl,?_⟩
    simp only [Option.mem_some_iff,exists_eq_left',decide_eq_true_eq,vt]
    refine ⟨fun h => ⟨s,⟨x,object,sect⟩,h⟩,?_⟩
    rintro ⟨s',⟨x',o',e'⟩,h⟩
    rw [object] at o'; cases o'; rw [sect] at e'; cases e'; exact h
  | Common a =>
    let keep : bald_macho_core.OutSec → Bool := fun s => decide (s.addr.val ≤ a.val ∧ a.val - s.addr.val < s.extent.size.val)
    have pred : ∀ s ∈ C.out_secs.val, RelocContext.is_tlv_definition.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1OutSecBool.call_mut a s = ok (keep s,a) := by
      intro s _
      unfold RelocContext.is_tlv_definition.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1OutSecBool.call_mut
      by_cases h : s.addr.val ≤ a.val
      · obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 a s.addr h
        have : (a >= s.addr) = True := by simpa using h
        have less : (d < s.extent.size) = (a.val - s.addr.val < s.extent.size.val) := by rw [← vd]; simp
        simp only [this,ite_true,run,lift,wraps,bind_ok,bald_macho_core.SectionExtent.allocated,less,keep,h,true_and]
      · have : (a >= s.addr) = False := by simpa using h
        simp [this,keep,h]
    obtain ⟨j,found⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter bald_macho_core.OutSec)
      RelocContext.is_tlv_definition.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1OutSecBool a keep (IteratorStream.slice C.out_secs) pred
    have start : RelocContext.is_tlv_definition C (.Common a) = (do
        let k ← core.option.Option.map RelocContext.is_tlv_definition.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1OutSecU32 (C.out_secs.val.find? keep) ()
        core.option.PartialEqOption.eq core.cmp.PartialEqU32 k (some bald_macho_types.S_THREAD_LOCAL_VARIABLES)) := by
      have first : core.slice.Slice.iter C.out_secs = ok ⟨C.out_secs,0⟩ := rfl
      simp only [RelocContext.is_tlv_definition,first,bind_ok,core.slice.iter.IteratorSliceIter.find,found,uncurry]
    rw [start]
    unfold Threaded
    change ∃ b, _ ∧ (b = true ↔ ∃ s ∈ C.out_secs.val.find? keep, _)
    cases C.out_secs.val.find? keep with
    | none => exact ⟨false,by simp [core.option.Option.map,same_is],by simp⟩
    | some s =>
      refine ⟨decide (s.flags.val % 256 = 0x13),?_,by simp⟩
      simp only [core.option.Option.map,RelocContext.is_tlv_definition.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1OutSecU32.call_once,bind_ok,same_is]
      simp only [bind_ok,bind_tc_ok,Option.mem_some_iff,exists_eq_left',flags_is]

/-- An error message is always made. -/
macro "message" : tactic => `(tactic|
  (simp only [bald_macho_input.MachoObject.sym_name,bind_ok,alloc.string.String.from_utf8_lossy,core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,
     alloc.fmt.format,core.hint.must_use,anyhow.error.Error.msg]
   repeat first | rfl | refine glue _ _ ?_
   all_goals (split <;> simp only [bind_ok] <;> repeat first | rfl | refine glue _ _ ?_)))

/-- **The check for a thread-local variable.** An import passes only if it has a cell, which Bald looks for before. -/
theorem valid_is (tidy : Tidy C) (row : Row (targets C) o x i y) (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id)
    {d : Option Def} (takes : MachoTargets.Takes (targets C) x o i y id d) {b : Bool} (contains : bald_macho_name_map.NameSet.contains C.imports.names id = ok b)
    (has : ∀ o' k' v, d = some (.Section o' k' v) → ∃ s, Has (targets C) o'.val k'.val s) :
    ∃ r, RelocContext.validate_tlv C o i = ok r ∧ (r = .Ok () ↔ match (generalizing := false) d with | some d => Threaded C d | none => b = false) := by
  obtain ⟨obj,sym,_,_⟩ := row
  have picked := MachoTargets.definition_is takes tidy.globals sym named
  replace picked : bald_macho_reloc_target.definition x o i C.object_names C.globals = ok d := picked
  replace obj : C.objects.val[o.val]? = some x := obj
  rw [← MachoTargets.wide] at obj sym
  unfold RelocContext.validate_tlv
  simp only [bald_macho_ids.ObjectId.index,bind_ok,MachoTargets.at_slice obj,bald_macho_ids.SymbolId.index,MachoTargets.at_vec sym,picked]
  cases d with
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,ite_true,RelocContext.symbol_name,bald_macho_ids.InputSymbolId.new,bind_ok,named,contains]
    cases b with
    | true =>
      refine ⟨.Err (),?_,by simp⟩
      simp only [ite_true]
      message
    | false => exact ⟨.Ok (),by simp,by simp⟩
  | some d =>
    obtain ⟨t,run,ht⟩ := threaded_is (C := C) d (fun o' k' v h => has o' k' v (by rw [h]))
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,run,bind_ok]
    cases t with
    | true => exact ⟨.Ok (),by simp,by simp [← ht]⟩
    | false =>
      refine ⟨.Err (),?_,by simp [← ht]⟩
      simp only [Bool.false_eq_true,ite_false,bald_macho_ids.SymbolId.index,bind_ok,MachoTargets.at_vec sym]
      message

#print axioms threaded_is
#print axioms valid_is

end MachoRelocThreads
