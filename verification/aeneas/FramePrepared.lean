import FrameBooked

/-! `prepare` of `bald-plt-unwind`: the layout gets one record for each section of the PLT that has entries, `.plt` in front of `.plt.sec`. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FrameSections (unbind)
open FramePlt (total_)
open FrameAdded (Plan Frag Frames File Skips)
open FrameBooked (Linked Book Adds)
namespace FramePrepared
variable {σ : Type} [Foreign σ] [Calls σ]
local notation "sectionAt" => SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index

/-- The plans are one for each section of the PLT that has entries, for all of its code, and no others. -/
structure Whole (plt : bald_layout_types.PltSections) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))) (ps : List Plan) : Prop where
  own : ∀ p ∈ ps, (p.section = plt.code ∨ plt.lazy = some p.section) ∧ ∃ s, sectionAt sections p.section = ok s ∧ p.span = s.size ∧ p.code_offset = 0#u64
  all_ : ∀ c, c = plt.code ∨ plt.lazy = some c → ∃ s, sectionAt sections c = ok s ∧ (s.size = 0#u64 ∨ ∃ p ∈ ps, p.section = c)
  /-- Later plans come first, so `.plt` is in front of `.plt.sec` in the section. -/
  order : (ps.map (·.section)).Sublist (plt.code :: plt.lazy.toList)

/-- `attach` calls `attach_one` for `.plt`, if it is a section of its own, and then for the entries that code calls. -/
theorem attach_calls {eh eh' : Frames (σ := σ)} {plt : bald_layout_types.PltSections} {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))} {files : Slice (File (σ := σ))}
    {hints : bald_plt_unwind_types.Hints} (ran : bald_plt_unwind.attach eh plt sections (.X86_64,files,hints) = ok (.Ok (),eh')) :
    ∃ mid, (match plt.lazy with
      | none => mid = eh
      | some c => bald_plt_unwind.attach_one eh { plt with code := c, header_size := 16#u64, entry_size := 16#u64 } sections (.X86_64,files,hints) = ok (.Ok (),mid)) ∧
      bald_plt_unwind.attach_one mid plt sections (.X86_64,files,hints) = ok (.Ok (),eh') := by
  have other : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc32 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  unfold bald_plt_unwind.attach at ran
  simp only [uncurry_apply_pair,other,bind_ok,Bool.false_eq_true,ite_false,show bald_elf_types.Arch.is_ppc64 .X86_64 = ok false from rfl] at ran
  cases lazy : plt.lazy with
  | none =>
    simp only [lazy] at ran
    exact ⟨eh,rfl,ran⟩
  | some c =>
    simp only [lazy] at ran ⊢
    obtain ⟨⟨r,mid⟩,first,ran⟩ := unbind ran
    simp only [uncurry_apply_pair] at ran
    cases r with
    | Ok u => exact ⟨mid,first,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran⟩
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,FrameSections.residual] at ran

variable {files : Slice (File (σ := σ))} {eh eh' : Frames (σ := σ)} {v : alloc.vec.Vec (Frag (σ := σ))} {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))}
  {hints : bald_plt_unwind_types.Hints}

omit [Calls σ] in
/-- With an `.eh_frame` and ordinary entries, only an empty section is left out. -/
theorem empty_ {plt : bald_layout_types.PltSections} (some_ : eh.input ≠ .None) (plain : plt.retpoline = false) (skips : Skips eh plt sections .X86_64) :
    ∃ s, sectionAt sections plt.code = ok s ∧ s.size = 0#u64 := by
  rcases skips with no | no | no | empty
  · exact absurd no some_
  · rw [plain] at no; cases no
  · have no := no.symm.trans (show bald_elf_types.Arch.is_x86_family .X86_64 = ok true by simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64])
    simp at no
  · exact empty

/-- **`attach` adds the records of the whole PLT**, one behind the other behind those of the inputs. -/
theorem attaches (linked : Linked σ) {plt : bald_layout_types.PltSections} (frags : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global eh.frags = ok v)
    (none_ : eh.generated = none) (long_ : 4 ≤ eh.size.val) (some_ : eh.input ≠ .None) (ordinary : plt.retpoline = false) (narrow : hints.wide = false) (plain : hints.bias = false)
    (short : eh.size.val+279 < 2^32) (ran : bald_plt_unwind.attach eh plt sections (.X86_64,files,hints) = ok (.Ok (),eh')) :
    ∃ ps, Book files v.val (eh.size.val-4) eh eh' ps ∧ Whole plt sections ps := by
  obtain ⟨mid,first,second⟩ := attach_calls ran
  have start := FrameBooked.opened (files := files) (v := v.val) none_ long_
  -- The first call, if there is one.
  obtain ⟨ps,book,more,less,own,all_,order⟩ : ∃ ps, Book files v.val (eh.size.val-4) eh mid ps ∧ mid.input = eh.input ∧ total_ ps ≤ 255 ∧
      (∀ p ∈ ps, plt.lazy = some p.section ∧ ∃ s, sectionAt sections p.section = ok s ∧ p.span = s.size ∧ p.code_offset = 0#u64) ∧
      (∀ c, plt.lazy = some c → ∃ s, sectionAt sections c = ok s ∧ (s.size = 0#u64 ∨ ∃ p ∈ ps, p.section = c)) ∧ (ps.map (·.section)).Sublist plt.lazy.toList := by
    cases lazy : plt.lazy with
    | none =>
      rw [lazy] at first
      obtain rfl := first
      exact ⟨[],start,rfl,by simp [total_],by simp,by simp,by simp⟩
    | some c =>
      rw [lazy] at first
      obtain ⟨ps,book,adds,less⟩ := FrameBooked.booked linked start frags narrow plain (by omega) first
      have input : mid.input = eh.input := by
        rcases FrameAdded.attached frags first with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,is,_⟩
        · rfl
        · rw [is]
      refine ⟨ps,book,input,by simpa [total_] using less,?_⟩
      rcases adds with ⟨rfl,skips⟩ | ⟨p,s,rfl,index,part,span,zero,_⟩
      · obtain ⟨s,index,zero⟩ := empty_ some_ (by exact ordinary) skips
        exact ⟨by simp,fun c' h => by obtain rfl := Option.some.inj h; exact ⟨s,index,.inl zero⟩,List.nil_sublist _⟩
      · refine ⟨fun q m => ?_,fun c' h => ?_,by rw [List.map_cons,part]; exact List.Sublist.refl _⟩
        · obtain rfl := List.mem_singleton.mp m
          exact ⟨congrArg some part.symm,s,by rw [part]; exact index,span,zero⟩
        · obtain rfl := Option.some.inj h
          exact ⟨s,index,.inr ⟨p,List.mem_singleton_self _,part⟩⟩
  have size := book.size
  obtain ⟨ps',book',adds,_⟩ := FrameBooked.booked linked book frags narrow plain (by omega) second
  refine ⟨ps',book',?_⟩
  rcases adds with ⟨rfl,skips⟩ | ⟨p,s,rfl,index,part,span,zero,_⟩
  · obtain ⟨s,index,zero⟩ := empty_ (by rw [more]; exact some_) ordinary skips
    refine ⟨fun p m => ⟨.inr (own p m).1,(own p m).2⟩,fun c h => ?_,order.cons _⟩
    rcases h with rfl | h
    · exact ⟨s,index,.inl zero⟩
    · exact all_ c h
  · refine ⟨fun q m => ?_,fun c h => ?_,by rw [List.map_cons,part]; exact order.cons_cons _⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨.inl part,s,by rw [part]; exact index,span,zero⟩
      · exact ⟨.inr (own q m).1,(own q m).2⟩
    · rcases h with rfl | h
      · exact ⟨s,index,.inr ⟨p,List.mem_cons_self ..,part⟩⟩
      · obtain ⟨s,index,h⟩ := all_ c h
        exact ⟨s,index,h.imp id fun ⟨q,m,h⟩ => ⟨q,List.mem_cons_of_mem _ m,h⟩⟩

/-- `prepare` is `attach` for a link with a PLT, and changes nothing without one. -/
theorem prepare_calls {info : Option (bald_layout_types.DynInfo (σ := σ))} {power10 : Bool} (ran : bald_plt_unwind.prepare eh info files sections (.X86_64,hints) power10 = ok (.Ok (),eh')) :
    (eh' = eh ∧ ∀ di, info = some di → bald_layout_types.DynamicPlt.entries di.layout.plt = ok none) ∨
      ∃ di plt, info = some di ∧ bald_layout_types.DynamicPlt.entries di.layout.plt = ok (some plt) ∧ bald_plt_unwind.attach eh plt sections (.X86_64,files,hints) = ok (.Ok (),eh') := by
  unfold bald_plt_unwind.prepare at ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨o,entries,ran⟩ := unbind ran
  cases o with
  | none =>
    simp only [ok.injEq,Prod.mk.injEq,true_and] at ran
    refine .inl ⟨ran.symm,fun di h => ?_⟩
    subst h; exact entries
  | some plt =>
    obtain ⟨⟨r,mid⟩,run,ran⟩ := unbind ran
    simp only [uncurry_apply_pair] at ran
    cases info with
    | none =>
      have no := Result.ok_injective entries
      cases no
    | some di =>
      refine .inr ⟨di,plt,rfl,entries,?_⟩
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,FrameSections.residual] at ran
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Bool.false_eq_true,ite_false,ok.injEq,Prod.mk.injEq,true_and] at ran
        rw [run,ran]

omit [Calls σ] in
theorem entries_ (d : bald_layout_types.DynamicPlt) : bald_layout_types.DynamicPlt.entries d = ok (match d with | .Entries plt => some plt | _ => none) := by
  cases d <;> rfl

/-- **`prepare` gives the layout one record for each section of the PLT that has entries**, for all of its code, one behind the other behind the records of the inputs. -/
theorem prepared (linked : Linked σ) {di : bald_layout_types.DynInfo (σ := σ)} {plt : bald_layout_types.PltSections} (has : di.layout.plt = .Entries plt) {power10 : Bool}
    (frags : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global eh.frags = ok v) (none_ : eh.generated = none) (long_ : 4 ≤ eh.size.val) (some_ : eh.input ≠ .None)
    (ordinary : plt.retpoline = false) (narrow : hints.wide = false) (plain : hints.bias = false) (short : eh.size.val+279 < 2^32)
    (ran : bald_plt_unwind.prepare eh (some di) files sections (.X86_64,hints) power10 = ok (.Ok (),eh')) :
    ∃ ps, Book files v.val (eh.size.val-4) eh eh' ps ∧ Whole plt sections ps := by
  rcases prepare_calls ran with ⟨_,no⟩ | ⟨di',plt',same,entries,ran⟩
  · have no := no di rfl
    rw [has,entries_] at no
    have no := Result.ok_injective no
    cases no
  · obtain rfl := Option.some.inj same
    rw [has,entries_] at entries
    obtain rfl := Option.some.inj (Result.ok_injective entries)
    exact attaches linked frags none_ long_ some_ ordinary narrow plain short ran

/-- A link without a PLT gets no record. -/
theorem unprepared {info : Option (bald_layout_types.DynInfo (σ := σ))} (no : ∀ di ∈ info, ∀ plt, di.layout.plt ≠ .Entries plt) {power10 : Bool}
    (ran : bald_plt_unwind.prepare eh info files sections (.X86_64,hints) power10 = ok (.Ok (),eh')) : eh' = eh := by
  rcases prepare_calls ran with ⟨same,_⟩ | ⟨di,plt,is,entries,_⟩
  · exact same
  · have no := no di is
    rw [entries_] at entries
    generalize di.layout.plt = d at no entries
    cases d with
    | Entries plt => exact absurd rfl (no plt)
    | None => have no := Result.ok_injective entries; cases no
    | Reserved _ => have no := Result.ok_injective entries; cases no

#print axioms attach_calls
#print axioms attaches
#print axioms prepare_calls
#print axioms prepared
#print axioms unprepared
end FramePrepared
