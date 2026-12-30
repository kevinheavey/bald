import MachoRelocTable
import MachoRelocLookups

/-! What `apply_relocs` answers when the loop over a section's relocations asks about one: whether its kind is allowed, what it names, and what to do
if the field is refused. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocAsks
open MachoTargets (Info Object Entry external number extern_is number_is at_vec at_slice)
open MachoRelocSites MachoRelocEach MachoRelocSection
set_option linter.unusedSimpArgs false

variable {arm : Bool} {C : RelocContext} {o : bald_macho_ids.ObjectId} {k : bald_macho_ids.InputSectionId} {x : Object} {s : MachoTargets.Sect}

abbrev Link (arm : Bool) := SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError arm
abbrev Sites (arm : Bool) := SectionSites.Insts.Bald_macho_reloc_fieldSectionSitesSiteError arm

/-- The state between two relocations: only what the last symbol was may change. -/
def Kept (arm : Bool) (C : RelocContext) (o : bald_macho_ids.ObjectId) (k : bald_macho_ids.InputSectionId) (routes : Bool) (v : SectionSites arm) : Prop :=
  v.link = ⟨C,o,k⟩ ∧ v.routes = routes ∧ Right C o v.last

/-- The text of an error doesn't matter, only that Bald gets to it. -/
local macro "said" : tactic => `(tactic|
  (simp only [bind_ok,core.fmt.rt.Argument.new_display,core.fmt.rt.Argument.new_lower_hex,core.fmt.Arguments.new,core.fmt.Arguments.from_str,
    alloc.fmt.format,core.hint.must_use,anyhow.error.Error.msg,anyhow.__private.format_err,anyhow.__private.must_use,bald_error.unsupported,
    Bool.false_eq_true,ite_true,ite_false]
   repeat first | rfl | refine MachoTargets.glue _ _ ?_))

theorem check_is (object : C.objects.val[o.val]? = some x) (sect : x.sections.val[k.val]? = some s) (r : Info) :
    ∃ y, (Link arm).check ⟨C,o,k⟩ r = ok y := by
  rw [← MachoTargets.wide] at object sect
  obtain ⟨b,extern,_⟩ := extern_is r
  obtain ⟨t,kind,_⟩ := MachoRelocTable.type_is r
  change ∃ y, SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.check _ r = ok y
  simp only [SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.check,bald_macho_ids.ObjectId.index,bald_macho_ids.InputSectionId.index,
    bind_ok,at_slice object,at_vec sect,bald_macho_reloc_target.got_extern,extern,kind]
  cases b with
  | true => exact ⟨_,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have total : ∃ y, bald_macho_core.import_ref_kind (SectionLink.ARCH arm) t = ok y := by
      unfold bald_macho_core.import_ref_kind
      split <;> split <;> exact ⟨_,rfl⟩
    obtain ⟨y,run⟩ := total
    rw [run,bind_ok]
    rcases y with _ | _ | _
    · exact ⟨.Ok (),by said⟩
    · exact ⟨.Ok (),by said⟩
    · exact ⟨.Err (),by said⟩

/-- Noting that a thread-local variable may be reached returns. -/
theorem looks (names : bald_macho_reloc.Site) (arch : bald_macho_core.Arch) : bald_macho_reloc.Site.look_for_thread_local names arch = ok () := by
  obtain ⟨t,kind,_⟩ := MachoRelocTable.type_is names.reloc
  have total : ∃ b, bald_macho_core.is_tlvp_reloc arch t = ok b := by
    unfold bald_macho_core.is_tlvp_reloc
    split <;> first | exact ⟨_,rfl⟩ | (split <;> exact ⟨_,rfl⟩)
  obtain ⟨b,tlv⟩ := total
  unfold bald_macho_reloc.Site.look_for_thread_local
  cases names.own.found with
  | Import n =>
    have has : ∃ b, bald_macho_name_map.NameMap.contains_key names.context.imports.tlv n = ok b := by
      unfold bald_macho_name_map.NameMap.contains_key core.slice.Slice.get core.option.Option.is_some_and bald_macho_names.NameId.index
      simp only [lift,bind_ok]
      split <;> exact ⟨_,rfl⟩
    obtain ⟨c,has⟩ := has
    simp only [has,bind_ok]
    cases c
    · rfl
    · simp only [ite_true,kind,tlv,bind_ok]; cases b <;> rfl
  | Address a => simp
  | Nothing => simp only [bind_ok,ite_true,kind,tlv]; cases b <;> rfl

theorem site_is {routes : Bool} {v : SectionSites arm} (kept : Kept arm C o k routes v) {r : Info} {n : Option bald_macho_ids.SymbolId} {found : Found}
    (named : symbol r = ok n) (finds : seek C o r n = ok found) :
    ∃ v', (Sites arm).site v r = ok ({ context := C, object := o, reloc := r, own := ⟨n,found⟩ },v') ∧ Kept arm C o k routes v' := by
  obtain ⟨link,same,right⟩ := kept
  obtain ⟨made,right'⟩ := new_is right named finds
  refine ⟨{ v with last := ⟨n,found⟩ },?_,link,same,right'⟩
  change SectionSites.Insts.Bald_macho_reloc_fieldSectionSitesSiteError.site v r = _
  simp only [SectionSites.Insts.Bald_macho_reloc_fieldSectionSitesSiteError.site,link,made,bind_ok,uncurry,looks]

/-- The relocation is not the call of a DTrace probe, which the claim leaves out. -/
def Quiet (arm : Bool) (x : Object) (r : Info) : Prop := ∀ out field, dtrace arm out field x r = ok (.Ok false,out)

/-- Noting an error returns if one is noted in this link. -/
private theorem notes (noted : Bool) (section_ : bald_macho_ids.ObjectId × bald_macho_ids.InputSectionId) (r : Info) (what : alloc.borrow.Cow Str String) :
    (noted = true → refusal.closure.Insts.CoreOpsFunctionFnTupleCow2StrStringResultTupleError.call (noted,section_,r) what = ok (.Ok ())) ∧
    (¬noted = true → refusal.closure.Insts.CoreOpsFunctionFnTupleCow2StrStringResultTupleError.call (noted,section_,r) what = fail .undef) := by
  constructor <;> intro h <;>
    simp [refusal.closure.Insts.CoreOpsFunctionFnTupleCow2StrStringResultTupleError.call,bald_macho_symbol_errors.places.Overflows.add,h]

/-- Bald has an error for a refused field, or notes one. -/
theorem refusal_is (object : C.objects.val[o.val]? = some x) (r : Info) (place : Std.U64) (len : Std.Usize) (e : bald_macho_reloc_field.Failure anyhow.Error) :
    Unreached (C.overflows = true) (refusal e C (o,k) r place len) ∨
      ∃ y, refusal e C (o,k) r place len = ok y ∧ (y = .Ok () → C.overflows = true) := by
  rw [← MachoTargets.wide] at object
  obtain ⟨t,kind,_⟩ := MachoRelocTable.type_is r
  have noted (what : alloc.borrow.Cow Str String) {m : Result (core.result.Result Unit anyhow.Error)}
      (h : m = refusal.closure.Insts.CoreOpsFunctionFnTupleCow2StrStringResultTupleError.call (C.overflows,(o,k),r) what) :
      Unreached (C.overflows = true) m ∨ ∃ y, m = ok y ∧ (y = .Ok () → C.overflows = true) := by
    by_cases n : C.overflows = true
    · exact .inr ⟨_,h.trans ((notes _ _ _ _).1 n),fun _ => n⟩
    · exact .inl ⟨n,h.trans ((notes _ _ _ _).2 n)⟩
  have named {m : Result (core.result.Result Unit anyhow.Error)} (h : m = ok (.Err ())) :
      Unreached (C.overflows = true) m ∨ ∃ y, m = ok y ∧ (y = .Ok () → C.overflows = true) := .inr ⟨_,h,nofun⟩
  unfold refusal
  simp only [uncurry,bald_macho_ids.ObjectId.index,bind_ok,at_slice object,kind]
  cases e with
  | Outside width => exact named (by said)
  | Width width => exact named (by said)
  | NoSlot => exact named (by said)
  | Name e => exact named (by said)
  | Unsupported => dsimp only; split <;> exact named (by said)
  | NotLoad => dsimp only; repeat' split
               all_goals exact named (by said)
  | Misaligned unit =>
    dsimp only
    split
    · refine noted ?_ ?_; rotate_left
      repeat first | rfl | refine MachoTargets.glue _ _ ?_
    · obtain ⟨n,times,times',_⟩ := Straight.times64 8#u64 (core.convert.num.FromU64U32.from unit) (by
        have : unit.val < 2^32 := unit.bv.isLt
        have : (core.convert.num.FromU64U32.from unit).val = unit.val := by simp
        rw [this]; change 8*unit.val ≤ _; scalar_tac)
      refine named ?_
      simp only [times,times',lift,bind_ok]
      said
  | Overflow value =>
    dsimp only
    by_cases arm64 : x.cputype = bald_macho_types.CPU_TYPE_ARM64 <;> simp only [arm64,ite_true,ite_false,bind_ok]
    all_goals repeat' split
    all_goals
      refine noted ?_ ?_; rotate_left
      repeat first | rfl | refine MachoTargets.glue _ _ ?_

theorem refuse_is (object : C.objects.val[o.val]? = some x) {r : Info} (quiet : Quiet arm x r) (place : Option Std.U64) :
    Refuses (Link arm) ⟨C,o,k⟩ (C.overflows = true) r place := by
  intro now e
  have object' := object
  rw [← MachoTargets.wide] at object'
  have same : (Link arm).refuse ⟨C,o,k⟩ now r place e = (do
      let y ← refusal e C (o,k) r (core.option.Option.unwrap_or place 0#u64) now.len
      ok (y,now)) := by
    change SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.refuse _ now r place e = _
    simp only [SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.refuse,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',lift,
      quiet now,uncurry,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]
    split <;> rfl
  rw [same]
  rcases refusal_is (k := k) object r (core.option.Option.unwrap_or place 0#u64) now.len e with ⟨no,failed⟩ | ⟨y,run,noted⟩
  · exact .inl ⟨no,by rw [failed]; simp⟩
  · exact .inr ⟨y,by rw [run]; simp,noted⟩

/-! ### Thunks -/

/-- Where branch number `index` of a section goes instead of an address: to that itself if no thunk is needed, or where `route` says. -/
structure Sends (C : RelocContext) (o : bald_macho_ids.ObjectId) (k : bald_macho_ids.InputSectionId) (routes : Bool) (index : Std.Usize) (place : Std.U64)
    (via : Int → Int) : Prop where
  direct : routes = false → ∀ t : Std.U64, via t.val = t.val
  thunk : routes = true → ∀ t w : Std.U64, C.thunks.2 (⟨o,k⟩,index) place t = .Ok w → (w.val : Int) = via t.val

theorem route_is {routes : Bool} {index : Std.Usize} {place : Std.U64} {via : Int → Int} (sends : Sends C o k routes index place via) :
    MachoRelocKinds.Routes (Sites arm) (Kept arm C o k routes) via index place := by
  intro v t kept
  obtain ⟨link,same,_⟩ := id kept
  have run : (Sites arm).route v index place t = ok (if routes then C.thunks.2 (⟨o,k⟩,index) place t else .Ok t,v) := by
    change SectionSites.Insts.Bald_macho_reloc_fieldSectionSitesSiteError.route v index place t = _
    simp only [SectionSites.Insts.Bald_macho_reloc_fieldSectionSitesSiteError.route,same,link,core.hint.cold_path,bald_macho_ids.AtomId.new,
      bald_macho_thunks.route,bind_ok,uncurry]
    cases routes <;> simp
  rw [run]
  cases routes with
  | false => exact .inl ⟨t,v,rfl,(sends.direct rfl t).symm,kept⟩
  | true =>
    cases sent : C.thunks.2 (⟨o,k⟩,index) place t with
    | Ok w => exact .inl ⟨w,v,by simp [sent],sends.thunk rfl t w sent,kept⟩
    | Err e => exact .inr ⟨e,v,by simp [sent],kept⟩

#print axioms check_is
#print axioms site_is
#print axioms refusal_is
#print axioms refuse_is
#print axioms route_is

end MachoRelocAsks
