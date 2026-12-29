import MachoRelocLookups
import MachoRelocTable

/-! What Bald's tables say of the two ends of a difference. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocEnds
open MachoTargets (Info external number)
open MachoKnown MachoRelocSites MachoRelocLookups
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : MachoTargets.Object} {r : Info}

/-- The table of known addresses has the target of a record, or does not know it. -/
def Agree (C : RelocContext) (o : bald_macho_ids.ObjectId) (r : Info) : Prop :=
  ∃ a, RelocContext.known_target C o r = ok a ∧ ∀ u, a = some u → bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u)

/-- The same for the object's own copy of it. -/
def AgreeOwn (C : RelocContext) (o : bald_macho_ids.ObjectId) (r : Info) : Prop :=
  ∀ K, C.known = some K → ∃ a, bald_macho_known_addresses.KnownAddresses.own_target K C.objects C.object_names o r = ok a ∧
    ∀ u, a = some u → bald_macho_reloc_target.own_reloc_target (targets C) o r = ok (.Ok u)

theorem agree_symbol (tidy : Tidy C) {i : Std.U32} {y : MachoTargets.Entry} (row : Row (targets C) o x i y) (ext : external r)
    (is : number r = i.val) : Agree C o r := by
  unfold Agree RelocContext.known_target
  cases k : C.known with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],nofun⟩
  | some K =>
    simp only [core.option.Try.branch,bind_ok]
    have tells := tidy.known K (by rw [k]; rfl)
    obtain ⟨a,run⟩ := known_total tells row ext is
    exact ⟨a,run,fun u h => known_symbol tells tidy.globals row ext is (by rw [← h]; exact run)⟩

theorem agree_section (tidy : Tidy C) {k : bald_macho_ids.InputSectionId} {s : MachoTargets.Sect} (object : C.objects.val[o.val]? = some x)
    (sect : x.sections.val[k.val]? = some s) (low : MachoRelocNames.Low s.addr) (ext : ¬external r) (is : number r = k.val + 1) : Agree C o r := by
  unfold Agree RelocContext.known_target
  cases q : C.known with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],nofun⟩
  | some K =>
    simp only [core.option.Try.branch,bind_ok]
    have tells := tidy.known K (by rw [q]; rfl)
    obtain ⟨a,run⟩ := section_total (T := targets C) tells object ext is sect
    exact ⟨a,run,fun u h => known_section (T := targets C) tells object ext is sect low (by rw [← h]; exact run)⟩

theorem agree_own (tidy : Tidy C) {i : Std.U32} {y : MachoTargets.Entry} (row : Row (targets C) o x i y) (seven : MachoTargets.type y = 7)
    (ext : external r) (is : number r = i.val) : AgreeOwn C o r :=
  fun K k => known_own (T := targets C) (tidy.known K (by rw [k]; rfl)) row seven ext is

/-- An unwind record is about the code beside it. -/
def Unwinds (s : MachoTargets.Sect) : Prop := s.sectname = toStr "__eh_frame"

/-- How far the field lies past the symbol that a SUBTRACTOR names, if that is in the same section. -/
def Behind (x : MachoTargets.Object) (s : MachoTargets.Sect) (from_ : Info) (v : Std.I128) : Prop :=
  v.val = 0 ∨ ∃ (i : Std.U32) (y : MachoTargets.Entry), external from_ ∧ number from_ = i.val ∧ x.symbols.val[i.val]? = some y ∧
    v.val = ((s.addr.val + from_.r_address.val.toNat) % 2^64 : Nat) - (y.n_value.val : Int) ∧ v.val < s.size.val

/-- **The ends of a difference.** -/
theorem ends_law {arm : Bool} {k : bald_macho_ids.InputSectionId} {s : MachoTargets.Sect} (object : C.objects.val[o.val]? = some x)
    (sect : x.sections.val[k.val]? = some s) {from_ to_ : Info} (low : 0 ≤ from_.r_address.val) {uf ut input : Std.U64}
    (second : bald_macho_reloc_target.reloc_target (targets C) o from_ = ok (.Ok uf)) (knows : Agree C o from_)
    (start : bald_macho_reloc_target.section_in_addr C.objects o from_ = ok input)
    (first : (if s.sectname = toStr "__eh_frame" then bald_macho_reloc_target.own_reloc_target (targets C) o to_
      else bald_macho_reloc_target.reloc_target (targets C) o to_) = ok (.Ok ut))
    (knows' : if s.sectname = toStr "__eh_frame" then AgreeOwn C o to_ else Agree C o to_) :
    ∃ behind, SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.ends (⟨C,o,k⟩ : SectionLink arm) from_ to_ = ok (.Ok (⟨ut,uf,input⟩,behind)) ∧
      0 ≤ behind.val ∧ Behind x s from_ behind := by
  have eh : bald_macho_input.MachoSection.is_section s bald_macho_types.SectionKind.EhFrame = ok (decide (s.sectname = toStr "__eh_frame")) := by
    by_cases h : s.sectname = toStr "__eh_frame" <;>
      simp [bald_macho_input.MachoSection.is_section,bald_macho_types.SectionKind.name,bald_macho_section_name.SectionName.Insts.CoreCmpPartialEqShared0Str.eq,h]
  have known : known_ends C o s from_ to_ = ok none ∨ known_ends C o s from_ to_ = ok (some ⟨ut,uf,input⟩) := by
    obtain ⟨a,run,right⟩ := knows
    unfold known_ends
    rw [run,bind_ok]
    cases a with
    | none => left; simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    | some u =>
      have : u = uf := by have := right u rfl; rw [second] at this; simpa using (ok_inj this).symm
      subst this
      simp only [core.option.Try.branch,bind_ok,eh]
      by_cases h : s.sectname = toStr "__eh_frame"
      · simp only [h,ite_true,decide_true] at first knows' ⊢
        cases q : C.known with
        | none => left; simp [core.option.FromResidual.from_residual]
        | some K =>
          obtain ⟨b,run',right'⟩ := knows' K q
          simp only [bind_ok,run']
          cases b with
          | none => left; simp [core.option.FromResidual.from_residual]
          | some v =>
            have : v = ut := by have := right' v rfl; rw [first] at this; simpa using (ok_inj this).symm
            subst this
            right; simp [start]
      · simp only [h,ite_false,decide_false,Bool.false_eq_true] at first knows' ⊢
        obtain ⟨b,run',right'⟩ := knows'
        simp only [bind_ok,run']
        cases b with
        | none => left; simp [core.option.FromResidual.from_residual]
        | some v =>
          have : v = ut := by have := right' v rfl; rw [first] at this; simpa using (ok_inj this).symm
          subst this
          right; simp [start]
  have whole := MachoTargets.ends_symbols (T := targets C) (sec := s) second start first
  simp only [targets] at whole
  obtain ⟨n,num,vn⟩ := MachoTargets.number_is from_
  obtain ⟨b,extern,hb⟩ := MachoTargets.extern_is from_
  generalize at_ : core.num.U64.wrapping_add s.addr (IScalar.hcast .U64 from_.r_address) = place
  have vp : place.val = (s.addr.val + from_.r_address.val.toNat) % 2^64 := by
    rw [← at_]
    have := UScalar.wrapping_add_val_eq s.addr (IScalar.hcast .U64 from_.r_address)
    rw [UScalar.size_def,(MachoRelocTable.offset_is from_ low).2] at this
    exact this
  obtain ⟨wp,_,_⟩ := WideInts.nat64 place
  obtain ⟨ws,_,_⟩ := WideInts.nat64 s.size
  -- The symbol of the SUBTRACTOR, and the distance from it.
  have far : ∃ sub beh, core.option.Option.filter (LinkSectionLinkSiteError.ends.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0Nlist64Bool arm)
        x.symbols.val[n.val]? from_ = ok sub ∧
      core.option.Option.map_or (LinkSectionLinkSiteError.ends.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0Nlist64I128 arm) sub 0#i128
        (core.convert.num.FromI128U64.from place) = ok beh ∧
      (beh.val = 0 ∨ ∃ y, external from_ ∧ x.symbols.val[n.val]? = some y ∧ beh.val = (place.val : Int) - y.n_value.val) := by
    cases sym : x.symbols.val[n.val]? with
    | none => exact ⟨none,0#i128,by simp [core.option.Option.filter],by simp [core.option.Option.map_or],.inl rfl⟩
    | some y =>
      cases b with
      | false =>
        exact ⟨none,0#i128,by simp [core.option.Option.filter,LinkSectionLinkSiteError.ends.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0Nlist64Bool.call_once,extern],
          by simp [core.option.Option.map_or],.inl rfl⟩
      | true =>
        obtain ⟨wy,_,_⟩ := WideInts.nat64 y.n_value
        obtain ⟨d,run,wraps,vd⟩ := WideInts.minus _ _ wp wy (by omega)
        refine ⟨some y,d,by simp [core.option.Option.filter,LinkSectionLinkSiteError.ends.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0Nlist64Bool.call_once,extern],
          ?_,.inr ⟨y,hb.mp rfl,rfl,vd⟩⟩
        simp only [core.option.Option.map_or,LinkSectionLinkSiteError.ends.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0Nlist64I128.call_once,lift,bind_ok,run,wraps]
  obtain ⟨sub,beh,filters,maps,far⟩ := far
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) (alloc.vec.Vec.deref x.symbols) (UScalar.cast .Usize n) =
      ok x.symbols.val[n.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,MachoTargets.wide,
      show (alloc.vec.Vec.deref x.symbols).val = x.symbols.val by simp [alloc.vec.Vec.deref]]
  rw [← MachoTargets.wide] at object sect
  have zero : (0#i128 : Std.I128).val = 0 := rfl
  refine ⟨if 0 ≤ beh.val ∧ beh.val < s.size.val then beh else 0#i128,?_,?_,?_⟩
  · unfold SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.ends
    simp only [bald_macho_ids.ObjectId.index,bind_ok,MachoTargets.at_slice object,bald_macho_ids.InputSectionId.index,MachoTargets.at_vec sect]
    have test := WideInts.window 0#i128 (core.convert.num.FromI128U64.from s.size) beh
    rw [zero,ws] at test
    rcases known with h | h <;>
      simp only [h,bind_ok,core.sync.atomic.AtomicBoolAlign1U8.store,RelocContext.target_context,whole,
        core.result.Result.Insts.CoreOpsTry.branch,lift,at_,num,got,filters,maps,test] <;>
      split <;> rename_i t <;> simp only [decide_eq_true_eq] at t <;> simp [t]
  · split
    · rename_i h; exact h.1
    · exact Int.le_refl _
  · split
    · rename_i h
      rcases far with z | ⟨y,ext,sym,is⟩
      · exact .inl z
      · exact .inr ⟨n,y,ext,vn.symm,sym,by rw [is,vp],h.2⟩
    · exact .inl rfl

/-- Bald takes a relocation if the claim's shapes allow it. -/
theorem check_total {arm : Bool} {k : bald_macho_ids.InputSectionId} {s : MachoTargets.Sect} (object : C.objects.val[o.val]? = some x)
    (sect : x.sections.val[k.val]? = some s) (ext : external r) :
    SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.check (⟨C,o,k⟩ : SectionLink arm) r = ok (.Ok ()) := by
  obtain ⟨b,extern,hb⟩ := MachoTargets.extern_is r
  have : b = true := hb.mpr ext
  subst this
  rw [← MachoTargets.wide] at object sect
  simp only [SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.check,bind_ok,bald_macho_ids.ObjectId.index,MachoTargets.at_slice object,
    bald_macho_ids.InputSectionId.index,MachoTargets.at_vec sect,bald_macho_reloc_target.got_extern,extern,ite_true]

#print axioms ends_law
#print axioms check_total

end MachoRelocEnds
