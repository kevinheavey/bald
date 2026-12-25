import GcStage
import ClassFacts

/-! `Agrees` from the byte that the parser notes for each section. -/
namespace BaldStage
open LinkObjects hiding rooted
open LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_closure (bald_section_class.SectionClass.gc_source bald_section_class.SectionClass.gc_name)
open ClassFacts (flagged rooted framed straced)
variable {τ : Type} [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ] {obj : GcFile τ} {old : ByteArray} {f : FileInfo}

/-- Bald noted the class of each section from the header and the name that the bytes give, and whether any has SHF_LINK_ORDER. -/
structure Classed (obj : GcFile τ) (old : ByteArray) (f : FileInfo) : Prop where
  rows : ∀ (si : Nat) s, f.sections[si]? = some s → ∃ h n c, obj.sections.val[si]? = some h ∧ h.sh_flags.val = s.flags ∧ h.sh_type.val = s.kind ∧
    Edited.called old f s = some (n.val.map Aeneas.Std.UScalar.val) ∧ obj.sec_class.val[si]? = some c ∧ ClassFacts.Noted h n c
  asks : (∃ s ∈ f.sections.toList, s.flags &&& 0x80 ≠ 0) → obj.may_have_link_order = true

private theorem scanned_is {h : bald_gc_closure.bald_elf_abi.Shdr} {s : Objects.Section} (flags : h.sh_flags.val = s.flags) (kind : h.sh_type.val = s.kind) :
    Edited.scanned s = true ↔ flagged h 2 ∨ flagged h 0x80 ∨ rooted h := by
  have three : s.flags &&& 0x200082 ≠ 0 ↔ s.flags &&& 2 ≠ 0 ∨ s.flags &&& 0x80 ≠ 0 ∨ s.flags &&& 0x200000 ≠ 0 := by
    show s.flags &&& (2 ||| 0x80 ||| 0x200000) ≠ 0 ↔ _
    rw [Nat.and_or_distrib_left,Nat.and_or_distrib_left,ne_eq,Nat.or_eq_zero_iff,Nat.or_eq_zero_iff]
    tauto
  unfold Edited.scanned rooted flagged
  rw [Bool.or_eq_true,bne_iff_ne,three,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,flags,kind]
  tauto

omit [bald_gc_closure.Calls τ] in
theorem Classed.readable (c : Classed obj old f) (si : Nat) (s : Objects.Section) (at_ : f.sections[si]? = some s) :
    GraphEdges.Readable obj si ↔ Edited.scanned s = true := by
  obtain ⟨h,n,k,row,flags,kind,_,class_,noted⟩ := c.rows si s at_
  rw [scanned_is flags kind]
  have source := (ClassFacts.noted_exact noted).1
  unfold GraphEdges.Readable
  rw [class_,row]
  simp only [Option.some.injEq,exists_eq_left']
  rw [source]
  have : (Aeneas.Std.Result.ok (decide (flagged h 2 ∨ rooted h)) = .ok true) ↔ (flagged h 2 ∨ rooted h) :=
    ⟨fun e => of_decide_eq_true (by simpa only [Aeneas.Std.Result.ok.injEq] using e),fun e => congrArg _ (decide_eq_true e)⟩
  rw [this]
  have asks : flagged h 0x80 → obj.may_have_link_order = true := fun on =>
    c.asks ⟨s,Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_),by rw [← flags]; exact on⟩
  unfold flagged at *
  tauto

private theorem letters : Function.Injective (Aeneas.Std.UScalar.val (ty := .U8)) := fun _ _ h => Aeneas.Std.UScalar.eq_of_val_eq h

private theorem framed_is (n : List Aeneas.Std.U8) : framed n = true ↔ isUnwind (n.map Aeneas.Std.UScalar.val) = true ∨
    (LinkReserved.ascii ".eh_frame.").isPrefixOf (n.map Aeneas.Std.UScalar.val) = true := by
  have one : LinkReserved.ascii ".eh_frame." =
      ([46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8] : List Aeneas.Std.U8).map Aeneas.Std.UScalar.val := by decide
  have two : ".eh_frame".toList.map Char.toNat =
      ([46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8] : List Aeneas.Std.U8).map Aeneas.Std.UScalar.val := by decide
  rw [framed,Bool.or_eq_true,decide_eq_true_eq,isUnwind,beq_iff_eq,one,two,(List.map_injective_iff.mpr letters).eq_iff,
    List.isPrefixOf_iff_prefix,List.isPrefixOf_iff_prefix]
  refine or_congr_right ⟨fun ⟨t,h⟩ => ⟨t.map _,by rw [← h,List.map_append]⟩,fun ⟨t,h⟩ => ?_⟩
  obtain ⟨a,b,e,first,_⟩ := List.map_eq_append_iff.mp h.symm
  exact ⟨b,by rw [e,List.map_injective_iff.mpr letters first]⟩

private theorem straced_is (n : List Aeneas.Std.U8) : straced n = true ↔ n.map Aeneas.Std.UScalar.val = LinkReserved.ascii ".sframe" := by
  have one : LinkReserved.ascii ".sframe" = ([46#u8,115#u8,102#u8,114#u8,97#u8,109#u8,101#u8] : List Aeneas.Std.U8).map Aeneas.Std.UScalar.val := by decide
  rw [straced,decide_eq_true_eq,one,(List.map_injective_iff.mpr letters).eq_iff]

private theorem unwinds_is {s : Objects.Section} {w : List Nat} (named : Edited.called old f s = some w) : Edited.unwinds old f s = isUnwind w := by
  unfold Edited.called at named
  obtain ⟨t,table,spelt⟩ := Option.bind_eq_some_iff.mp named
  unfold Edited.unwinds
  rw [table]
  simp only [Option.any_some]
  cases read : nameAt old t (number old (number old 40 8 + 64*s.index) 4) with
  | error _ => rw [read] at spelt; cases spelt
  | ok _ => rw [read] at spelt; cases spelt; rfl

private theorem loaded_is {s : Objects.Section} {w : List Nat} (named : Edited.called old f s = some w) (loaded : tablesLoaded old f = true)
    (ms : s ∈ f.sections.toList) (off : s.flags &&& 2 = 0) (on : Edited.scanned s = true) :
    isUnwind w = false ∧ (LinkReserved.ascii ".eh_frame.").isPrefixOf w = false ∧ w ≠ LinkReserved.ascii ".sframe" := by
  have := List.all_eq_true.mp loaded s ms
  unfold Edited.called at named
  obtain ⟨t,table,spelt⟩ := Option.bind_eq_some_iff.mp named
  rw [off,on,table] at this
  dsimp only at this
  cases read : nameAt old t (number old (number old 40 8 + 64*s.index) 4) with
  | error _ => rw [read] at spelt; cases spelt
  | ok _ =>
    rw [read] at spelt this
    cases spelt
    simp only [bne_self_eq_false,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_true'] at this
    exact ⟨beq_eq_false_iff_ne.mpr this.1.1,this.1.2,this.2⟩

/-- `Agrees.facts`, for an object that the reference accepts. -/
theorem Classed.facts (c : Classed obj old f) (loaded : tablesLoaded old f = true) (si : Aeneas.Std.Usize) (s : Objects.Section)
    (at_ : f.sections[si.val]? = some s) (on : Edited.scanned s = true) : ∃ k : ScanRows.Facts,
      bald_gc_closure.bald_gc_section_scan.section_facts obj si = .ok (k.pinned,k.frames,k.sframe) ∧
      (k.frames = true ↔ Edited.unwinds old f s = true ∨ ∃ w, Edited.called old f s = some w ∧ (LinkReserved.ascii ".eh_frame.").isPrefixOf w = true) ∧
      (k.sframe = true ↔ Edited.called old f s = some (LinkReserved.ascii ".sframe")) := by
  obtain ⟨h,n,k,row,flags,kind,named,class_,noted⟩ := c.rows si.val s at_
  obtain ⟨p,_,facts⟩ := (ClassFacts.noted_exact noted).2 ((scanned_is flags kind).mp on)
  have ran {x} (is : bald_section_class.SectionClass.gc_name k = .ok (some x)) :
      bald_gc_closure.bald_gc_section_scan.section_facts obj si = .ok x := by
    unfold bald_gc_closure.bald_gc_section_scan.section_facts
    have : Aeneas.Std.Slice.index_usize obj.sec_class si = .ok k := by unfold Aeneas.Std.Slice.index_usize; rw [show obj.sec_class[si]? = some k from class_]
    rw [this]
    simp only [Aeneas.Std.bind_ok]
    rw [is]
    simp only [Aeneas.Std.bind_ok]
  rw [unwinds_is named,named]
  simp only [Option.some.injEq,exists_eq_left']
  by_cases low : ¬flagged h 2 ∧ rooted h
  · rw [ite_eq_left low] at facts
    obtain ⟨one,two,three⟩ := loaded_is named loaded (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_)) (by rw [← flags]; exact not_not.mp low.1) on
    exact ⟨⟨true,false,false⟩,ran facts,by simp [one,two],by simp [three]⟩
  · rw [ite_eq_right low] at facts
    exact ⟨⟨p,framed n.val,straced n.val⟩,ran facts,framed_is _,straced_is _⟩

#print axioms Classed.readable
#print axioms Classed.facts
end BaldStage
