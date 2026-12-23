import PeRelocApply

/-! CodeView's relocations: a section's number, an offset in it, and an RVA. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink PeLink.Reloc PeField PeRelocRule PeRelocApply
namespace PeRelocDebug
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The reference's entry for a type that CodeView uses. -/
def wanted (x86 : Bool) : debug.Kind → Entry
  | .Offset => .rule ⟨.sectionOffset,.bytes 4 (if x86 then .wrap else .either)⟩
  | .Number => .rule ⟨.sectionNumber,.bytes 2 .wrap⟩
  | .Rva => if x86 then .rule ⟨.offset,.bytes 4 .wrap⟩ else .rule ⟨.rva,.bytes 4 .either⟩

/-- Every kind stands for the reference's own entry. -/
theorem kind_entry (i : RelocInput) (h : i.machine.val = 0x8664 ∨ i.machine.val = 0xaa64 ∨ i.machine.val = 0x14c) :
    ∃ k, debug.kind i.machine i.rtype = ok k ∧ ∀ k', k = some k' →
      PeLink.Reloc.entry .microsoft (machine i) i.rtype.val = wanted (decide (i.machine.val = 0x14c)) k' := by
  unfold debug.kind
  split <;> rename_i m
  · rw [show machine i = .x64 by rw [machine,m]; rfl,m]
    split <;> rename_i t <;> first
      | (rw [t]; exact ⟨_,rfl,fun _ h => by cases h; rfl⟩)
      | exact ⟨_,rfl,nofun⟩
  · rw [show machine i = .arm64 by rw [machine,m]; rfl,m]
    split <;> rename_i t <;> first
      | (rw [t]; exact ⟨_,rfl,fun _ h => by cases h; rfl⟩)
      | exact ⟨_,rfl,nofun⟩
  · rw [show machine i = .i386 by rw [machine,m]; rfl,m]
    split <;> rename_i t <;> first
      | (rw [t]; exact ⟨_,rfl,fun _ h => by cases h; rfl⟩)
      | exact ⟨_,rfl,nofun⟩
  · rename_i a b
    rcases h with h | h | h
    · exact absurd (type_is _ _ h) a
    · exact absurd (type_is _ _ h) b
    · exact absurd (type_is _ _ h) m

/-- A symbol without a section keeps its addend. An absolute one has an RVA
that is cut to the field. Otherwise the field holds what the reference's
rule says, and a number that does not fit is refused. -/
theorem apply_debug (file : Slice Std.U8) (k : debug.Kind) (i : RelocInput) (h : Laid i)
    (none_fixed : i.target_absolute = true → i.target_section_offset = none) :
    ∃ r after, debug.apply file k i = ok (r,after) ∧ match k with
      | .Offset => if i.target_section_offset = none then r = .Ok () ∧ after = file else
          Edited file after i.field.val 4 r
            (new ⟨.sectionOffset,.bytes 4 (if i.machine.val = 0x14c then .wrap else .either)⟩ (place i) (PeRelocApply.target i))
      | .Number => Edited file after i.field.val 2 r (new ⟨.sectionNumber,.bytes 2 .wrap⟩ (place i) (PeRelocApply.target i))
      | .Rva => Edited file after i.field.val 4 r
          (new (if i.target_absolute then ⟨.offset,.bytes 4 .wrap⟩ else ⟨.rva,.bytes 4 .either⟩) (place i) (PeRelocApply.target i)) := by
  cases k with
  | Offset =>
    cases is : i.target_section_offset with
    | none => exact ⟨_,_,by follow [debug.apply,section_offset,is],by simp⟩
    | some n =>
      have moving : i.target_absolute = false := by
        cases f : i.target_absolute
        · rfl
        · exact absurd (none_fixed f) (by simp [is])
      have big := h.offset n is
      have big' : ¬n > 4294967295#u64 := fun h => absurd big (Nat.not_le.mpr h)
      obtain ⟨r,after,run,e,has⟩ := PeRelocData.section_offset_error file i
      have run' : debug.apply file .Offset i = ok (r,after) := by
        simp only [debug.apply,run,bind_ok,bind_tc_ok,uncurry]
        split
        · rename_i u; cases u; rfl
        · rename_i f
          cases f <;> first | rfl | exact absurd rfl (has (by simp [is]))
      refine ⟨r,after,run',?_⟩
      simp only [reduceCtorEq,ite_false]
      by_cases x86 : i.machine.val = 0x14c
      · refine edited e fun w => ?_
        simp only [x86,ite_true]
        exact is ▸ offset_wrap_rule i moving h w
      · refine edited e fun w => ?_
        simp only [x86,ite_false]
        exact is ▸ offset_rule i moving h w
  | Number =>
    obtain ⟨r,after,run,e⟩ := PeRelocData.section_number file i
    exact ⟨r,after,by follow [debug.apply,run],edited e (number_rule i)⟩
  | Rva =>
    cases fixed : i.target_absolute with
    | false =>
      obtain ⟨r,after,run,e⟩ := PeRelocData.rva32 file i
      exact ⟨r,after,by follow [debug.apply,run,fixed,Bool.false_eq_true],edited e (rva_rule i fixed)⟩
    | true =>
      obtain ⟨r,after,run,e⟩ := PeRelocData.add32 file i.field (core.num.U64.wrapping_sub i.target_rva i.image_base)
      refine ⟨r,after,by follow [debug.apply,run,fixed],edited e fun w => ?_⟩
      refine wrapped (n := 4) (u := extend 64 i.target_rva.val - i.image_base.val) ?_ ?_
      · simp only [Formula.compute,PeRelocApply.target,fixed,ite_true]
      · rw [sub_mod]
        change (2 ^ 32 : Int) ∣ _
        rcases signed i.target_rva with e | e <;> rw [e] <;> omega

/-- On i386 the reference cuts every RVA. Where Bald stores one, it stores
the same. -/
theorem rva_same (i : RelocInput) (moving : i.target_absolute = false) (w v : Nat)
    (h : new ⟨.rva,.bytes 4 .either⟩ (place i) (PeRelocApply.target i) w = some v) :
    new ⟨.offset,.bytes 4 .wrap⟩ (place i) (PeRelocApply.target i) w = some v := by
  rw [← rva_rule i moving,fitted] at h
  rw [← rva_wrap_rule i moving,← low_extend]
  split at h
  · exact h
  · cases h

#print axioms kind_entry
#print axioms apply_debug
#print axioms rva_same

end PeRelocDebug
