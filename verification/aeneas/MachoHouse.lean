import MachoSettle
import MachoLinkMeaning

/-! The section that merging picks for an atom is one that the claim allows: `names` and `kindOf`. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
open MachoLink.Meaning.Link (names kindOf)
namespace MachoHouse
set_option linter.unusedSimpArgs false

/-- A name in Bald and in the claim. -/
def Spells (s : Str) (t : String) : Prop := CoreLink.spell s.utf8 = t

theorem utf8_inj {s t : Str} (h : s.utf8 = t.utf8) : s = t := by
  have h := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [Str.utf8,List.toList_toArray] at h
  refine Slice.eq_iff .. |>.mpr (List.map_injective_iff.mpr ?_ h)
  intro a b e
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat e
  have ha : a.val < 256 := a.bv.isLt
  have hb : b.val < 256 := b.bv.isLt
  simpa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

theorem Spells.is {s l : Str} {t u : String} (h : Spells s t) (lit : Spells l u) : s = l ↔ t = u := by
  constructor
  · rintro rfl; exact h.symm.trans lit
  · rintro rfl
    apply utf8_inj
    rw [← CoreLink.plain_spell s.utf8,← CoreLink.plain_spell l.utf8]
    exact congrArg _ (h.trans lit.symm)

theorem str_eq {s l : Str} {b} (run : core.str.traits.PartialEqStr.eq s l = ok b) : b = true ↔ s = l := by
  unfold core.str.traits.PartialEqStr.eq at run
  rw [← got run]; exact decide_eq_true_iff

theorem type_is (f : Std.U32) : (f &&& bald_macho_types.SECTION_TYPE).val = f.val%256 := by
  unfold bald_macho_types.SECTION_TYPE
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod f.val 8

/-- **The names of the output section are allowed.** -/
theorem names_in {sec : bald_macho_input.MachoSection} {separate : Bool} {routing : bald_macho_section_renames.Routing} {n : Str × Str} {p : MachoLink.Piece}
    (seg : Spells sec.segname p.segment) (sect : Spells sec.sectname p.name) (flags : sec.flags.val = p.flags) (no1 : routing.sections.entries = []) (no2 : routing.segments.entries = [])
    (known : p.segment = "__IMPORT" → p.flags%256 = 6) (run : section_names sec separate routing = ok n) : ∃ x ∈ names p, Spells n.1 x.1 ∧ Spells n.2 x.2 := by
  -- What constant data becomes.
  have data : ∀ {a b : Str} {x y : String}, Spells a x → Spells b y → (x,y) ∈ names p → (x = "__DATA" → ("__DATA_CONST",y) ∈ names p) →
      (do let b1 ← bald_macho_section_renames.Routing.active routing
          if b1 then bald_macho_section_renames.Routing.input routing a b else bald_macho_section_renames.Routing.unrouted routing a b) = ok n →
        ∃ x ∈ names p, Spells n.1 x.1 ∧ Spells n.2 x.2 := by
    intro a b x y ha hb own const run
    have off : bald_macho_section_renames.Routing.active routing = ok false := by
      unfold bald_macho_section_renames.Routing.active std.collections.hash.map.HashMap.is_empty
      simp [no1,no2]
    have run : bald_macho_section_renames.Routing.unrouted routing a b = ok n := by simpa [off] using run
    unfold bald_macho_section_renames.Routing.unrouted at run
    obtain ⟨c,c_,run⟩ := step run
    have c_ := str_eq c_
    cases c with
    | false => rw [← got (show ok (a,b) = ok n from run)]; exact ⟨_,own,ha,hb⟩
    | true =>
      obtain ⟨d,_,run⟩ := step (show (bald_macho_section_renames.const_data _ _ _ _ >>= _) = ok n from run)
      cases d with
      | false => rw [← got (show ok (a,b) = ok n from run)]; exact ⟨_,own,ha,hb⟩
      | true =>
        rw [← got (show ok (_,b) = ok n from run)]
        refine ⟨_,const ((ha.is (u := "__DATA") (by unfold Spells; decide +kernel)).mp (c_.mp rfl)),?_,hb⟩
        show Spells (toStr "__DATA_CONST") "__DATA_CONST"
        unfold Spells; decide +kernel
  -- Every name has a form for constants, if it is in `__DATA`.
  have own : (p.segment,p.name) ∈ names p := by unfold names; simp
  have const : ∀ {x y : String}, (x,y) ∈ names p → x = "__DATA" → ("__DATA_CONST",y) ∈ names p := by
    rintro x y m rfl
    unfold names at m ⊢
    simp only at m ⊢
    rcases List.mem_append.mp m with m | m
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨("__DATA",y),List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩)
    · obtain ⟨_,_,e⟩ := List.mem_map.mp m
      simp at e
  unfold section_names at run
  obtain ⟨a,a_,run⟩ := step run
  obtain rfl : sec.segname = a := got a_
  obtain ⟨b,b_,run⟩ := step run
  obtain rfl : sec.sectname = b := got b_
  obtain ⟨c,c_,run⟩ := step run
  have c_ := (str_eq c_).trans (seg.is (u := "__TEXT") (by unfold Spells; decide +kernel))
  obtain ⟨⟨u,v⟩,pick,run⟩ := step run
  -- A string goes to the strings, or stays.
  have strings : ∀ {t}, bald_macho_input.MachoSection.sect_type sec = ok t →
      (if t = bald_macho_types.S_CSTRING_LITERALS then bald_macho_literal_fold.literal_names sec.segname sec.sectname separate else ok (sec.segname,sec.sectname)) = ok (u,v) →
        ∃ x y, Spells u x ∧ Spells v y ∧ (x,y) ∈ names p := by
    intro t t_ pick
    have t_ : t.val = p.flags%256 := by rw [← flags,← type_is]; exact congrArg _ (got t_).symm
    split at pick
    · rename_i two
      unfold bald_macho_literal_fold.literal_names at pick
      cases separate with
      | true => 
        obtain ⟨rfl,rfl⟩ : sec.segname = u ∧ sec.sectname = v := by simpa using pick
        exact ⟨_,_,seg,sect,own⟩
      | false =>
        obtain ⟨d,_,pick⟩ := step (show (core.cmp.impls.PartialEqShared.ne _ _ _ >>= _) = ok (u,v) from pick)
        cases d with
        | false =>
          obtain ⟨rfl,rfl⟩ : sec.segname = u ∧ sec.sectname = v := by simpa using pick
          exact ⟨_,_,seg,sect,own⟩
        | true =>
          obtain ⟨rfl,rfl⟩ : toStr "__TEXT" = u ∧ toStr "__cstring" = v := by simpa using pick
          refine ⟨"__TEXT","__cstring",by unfold Spells; decide +kernel,by unfold Spells; decide +kernel,?_⟩
          have two : p.flags%256 = 2 := by rw [← t_,two]; unfold bald_macho_types.S_CSTRING_LITERALS; rfl
          unfold names
          simp [two]
    · obtain ⟨rfl,rfl⟩ : sec.segname = u ∧ sec.sectname = v := by simpa using pick
      exact ⟨_,_,seg,sect,own⟩
  have found : ∃ x y, Spells u x ∧ Spells v y ∧ (x,y) ∈ names p := by
    cases c with
    | true =>
      obtain ⟨d,d_,pick⟩ := step (show (core.str.traits.PartialEqStr.eq _ _ >>= _) = ok (u,v) from pick)
      have d_ := (str_eq d_).trans (sect.is (u := "__StaticInit") (by unfold Spells; decide +kernel))
      cases d with
      | true =>
        obtain ⟨rfl,rfl⟩ : toStr "__TEXT" = u ∧ toStr "__text" = v := by simpa using pick
        refine ⟨"__TEXT","__text",by unfold Spells; decide +kernel,by unfold Spells; decide +kernel,?_⟩
        unfold names
        simp [c_.mp rfl,d_.mp rfl]
      | false =>
        obtain ⟨t,t_,pick⟩ := step (show (bald_macho_input.MachoSection.sect_type _ >>= _) = ok (u,v) from pick)
        exact strings t_ pick
    | false =>
      obtain ⟨e,e_,pick⟩ := step (show (core.str.traits.PartialEqStr.eq _ _ >>= _) = ok (u,v) from pick)
      have e_ := (str_eq e_).trans (seg.is (u := "__IMPORT") (by unfold Spells; decide +kernel))
      cases e with
      | true =>
        obtain ⟨d,_,pick⟩ := step (show (core.str.traits.PartialEqStr.eq _ _ >>= _) = ok (u,v) from pick)
        cases d with
        | true =>
          obtain ⟨rfl,rfl⟩ : toStr "__DATA" = u ∧ toStr "__nl_symbol_ptr" = v := by simpa using pick
          refine ⟨"__DATA","__nl_symbol_ptr",by unfold Spells; decide +kernel,by unfold Spells; decide +kernel,?_⟩
          unfold names
          simp [known (e_.mp rfl)]
        | false =>
          obtain ⟨t,t_,pick⟩ := step (show (bald_macho_input.MachoSection.sect_type _ >>= _) = ok (u,v) from pick)
          exact strings t_ pick
      | false =>
        obtain ⟨t,t_,pick⟩ := step (show (bald_macho_input.MachoSection.sect_type _ >>= _) = ok (u,v) from pick)
        exact strings t_ pick
  obtain ⟨x,y,hx,hy,m⟩ := found
  exact data hx hy m (const m) run

/-! ## Types -/

theorem frame_kind {k : Std.U32} (run : (match k with | 0#uscalar => ok true | 11#uscalar => ok true | _ => ok false) = ok true) : k.val ∈ [0,6,7,8,20,11] := by
  split at run
  all_goals first | (simp at run; done) | decide

/-- The types that merging puts together are alike for the system. -/
theorem compatible {sec : bald_macho_input.MachoSection} {f : Std.U32} (run : bald_macho_input.MachoSection.compatible_type sec f = ok true) :
    kindOf sec.flags.val = kindOf f.val := by
  have go : sec.flags.val%256 = f.val%256 ∨ (sec.flags.val%256 ∈ [0,6,7,8,20,11] ∧ f.val%256 ∈ [0,6,7,8,20,11]) := by
    unfold bald_macho_input.MachoSection.compatible_type at run
    obtain ⟨k,k_,run⟩ := step run
    obtain ⟨i,i_,run⟩ := step run
    have k_ : k.val = f.val%256 := by rw [← type_is]; exact congrArg _ (got k_).symm
    have i_ : i.val = sec.flags.val%256 := by rw [← type_is]; exact congrArg _ (got i_).symm
    rw [← k_,← i_]
    split at run
    · rename_i e; exact .inl (congrArg _ e)
    right
    obtain ⟨b,b_,run⟩ := step run
    cases b with
    | true => 
      repeat' split at b_
      all_goals first | (simp at b_; done) | (constructor <;> decide)
    | false =>
      obtain ⟨c,_,run⟩ := step (show (bald_macho_input.MachoSection.in_segment _ _ >>= _) = ok true from run)
      cases c with
      | false => simp at run
      | true =>
      obtain ⟨d,_,run⟩ := step (show (bald_macho_input.MachoSection.is_section _ _ >>= _) = ok true from run)
      cases d with
      | false => simp at run
      | true =>
      obtain ⟨e,e_,run⟩ := step (show ((_ : Result Bool) >>= _) = ok true from run)
      cases e with
      | false => simp at run
      | true =>
      rw [ite_eq_left rfl] at run
      exact ⟨frame_kind e_,frame_kind run⟩
  unfold kindOf
  rcases go with e | ⟨a,b⟩
  · rw [e]
  · have plain : ∀ n ∈ [0,6,7,8,20,11], [9,0xa,0x11,0x12,0x13].contains n = false := by decide
    rw [plain _ a,plain _ b]; rfl

/-- **The type of the output section is allowed**, and it says that it has code if an atom does. -/
theorem kind_in {separate : Bool} {routing : bald_macho_section_renames.Routing} {sec : bald_macho_input.MachoSection} {s : bald_macho_core.OutSec} {x : MachoLink.Bald.Part}
    (h : MachoSettle.Suits separate routing sec s x) : kindOf s.flags.val = kindOf sec.flags.val ∧ (sec.flags.val &&& 0x80000400 ≠ 0 → s.flags.val &&& 0x80000400 ≠ 0) := by
  have same : ∀ {f g : Std.U32}, MachoSettle.kind f = MachoSettle.kind g → kindOf f.val = kindOf g.val := by
    intro f g e
    have e := congrArg UScalar.val e
    unfold MachoSettle.kind at e
    rw [type_is,type_is] at e
    unfold kindOf; rw [e]
  refine ⟨?_,fun code none_ => code ?_⟩
  · rcases h.type with e | ⟨f,e,c⟩
    · exact (same e).symm
    · exact (same e).symm.trans (compatible c).symm
  · have own := congrArg UScalar.val h.code
    rw [UScalar.val_and,UScalar.val_and] at own
    have a : ATTRIBUTES.val = 0x80000400 := by
      unfold ATTRIBUTES bald_macho_types.S_ATTR_PURE_INSTRUCTIONS bald_macho_types.S_ATTR_SOME_INSTRUCTIONS; decide
    rw [a,Nat.and_assoc,Nat.and_comm 0x80000400,none_,Nat.and_zero] at own
    exact own.symm

#print axioms names_in
#print axioms kind_in
end MachoHouse
