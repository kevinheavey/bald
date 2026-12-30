import CoffTitles

/-! What parsing notes of the names of sections: an object says which rare families it has (`has_sections`), so that later passes can leave out the others. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open CoffHeader (back)
namespace CoffFamilies
set_option linter.unusedSimpArgs false

/-- `.tls` and `.rsrc`. -/
def tls : List Std.U8 := [46#u8,116#u8,108#u8,115#u8]
def rsrc : List Std.U8 := [46#u8,114#u8,115#u8,114#u8,99#u8]

def Has (f family : SectionFamilies) : Prop := f.bv &&& family.bv ≠ 0#8

/-- `f` has the family of a section with this name, if that is thread-local data or resources. -/
structure Flagged (f : SectionFamilies) (name_ : List Std.U8) : Prop where
  tls : tls <+: name_ → Has f SectionFamilies.TLS
  rsrc : rsrc <+: name_ → Has f SectionFamilies.RSRC

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem zero_iff (x : Std.U8) : x = 0#u8 ↔ x.bv = 0#8 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact UScalar.eq_of_val_eq (by show x.bv.toNat = _; rw [h]; rfl)

theorem contains_exact (f family : SectionFamilies) : ∃ b, SectionFamilies.contains f family = ok b ∧ (b = true ↔ Has f family) := by
  refine ⟨(f &&& family : Std.U8) != 0#u8,by simp only [SectionFamilies.contains,lift,bind_ok,bind_tc_ok],?_⟩
  rw [bne_iff_ne,ne_eq,zero_iff]
  rfl

private theorem either {a b c : BitVec 8} (h : a &&& c ≠ 0#8 ∨ b &&& c ≠ 0#8) : (a ||| b) &&& c ≠ 0#8 := by
  intro e
  have bit : ∀ i : Nat, ((a.getLsbD i || b.getLsbD i) && c.getLsbD i) = false := by
    intro i
    have := congrArg (·.getLsbD i) e
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_zero] using this
  have each : ∀ x y z : Bool, ((x || y) && z) = false → (x && z) = false ∧ (y && z) = false := by decide
  rcases h with h | h <;> refine h (BitVec.eq_of_getLsbD_eq fun i _ => ?_) <;> rw [BitVec.getLsbD_and,BitVec.getLsbD_zero]
  · exact (each _ _ _ (bit i)).1
  · exact (each _ _ _ (bit i)).2

/-- Nothing is taken away. -/
theorem insert_exact {f g r : SectionFamilies} (run : SectionFamilies.insert f g = ok r) : ∀ family, Has f family ∨ Has g family → Has r family := by
  simp only [SectionFamilies.insert,lift,bind_ok,bind_tc_ok,Result.ok.injEq] at run
  subst run
  exact fun family h => either h

theorem Flagged.more {f g : SectionFamilies} {l : List Std.U8} (h : Flagged f l) (more : ∀ family, Has f family → Has g family) : Flagged g l :=
  ⟨fun p => more _ (h.tls p),fun p => more _ (h.rsrc p)⟩

theorem of_flags {s : Slice Std.U8} {f : SectionFamilies} (run : SectionFamilies.of s = ok f) : Flagged f s.val := by
  have get : ∀ {a b : Std.U8} {l : List Std.U8}, a :: b :: l <+: s.val → ¬(Slice.len s < 2#usize) ∧ Slice.index_usize s 0#usize = ok a ∧ Slice.index_usize s 1#usize = ok b := by
    rintro a b l ⟨t,ht⟩
    have ht := ht.symm
    have long : 2 ≤ s.val.length := by rw [ht]; simp
    obtain ⟨x,rx,xv⟩ := Straight.result (Slice.index_usize_spec s 0#usize (by show 0 < s.val.length; omega))
    obtain ⟨y,ry,yv⟩ := Straight.result (Slice.index_usize_spec s 1#usize (by show 1 < s.val.length; omega))
    refine ⟨by scalar_tac,?_,?_⟩
    · rw [rx,xv]; simp [ht]
    · rw [ry,yv]; simp [ht]
  have starts : ∀ (l : List Std.U8) {t : Slice Std.U8}, t.val = l → l <+: s.val → core.slice.Slice.starts_with core.cmp.PartialEqU8 s t = ok true := by
    intro l t e p
    rw [core.slice.Slice.starts_with_u8,e]
    exact congrArg ok (List.isPrefixOf_iff_prefix.mpr (p.map _))
  unfold SectionFamilies.of at run
  constructor <;> intro p <;> obtain ⟨long,zero,one⟩ := get p <;>
    simp only [long,zero,one,ite_false,bind_ok,bind_tc_ok,lift] at run
  · change (core.slice.Slice.starts_with core.cmp.PartialEqU8 s (Array.make 4#usize [46#u8,116#u8,108#u8,115#u8]).to_slice >>= fun b => if b then ok SectionFamilies.TLS else ok 0#u8) = ok f at run
    rw [starts tls (by simp [Array.make,tls]) p] at run
    simp only [bind_tc_ok,ite_true] at run
    rw [← ok_inj run]; unfold Has; decide +kernel
  · change (core.slice.Slice.starts_with core.cmp.PartialEqU8 s (Array.make 5#usize [46#u8,114#u8,115#u8,114#u8,99#u8]).to_slice >>= fun b => if b then ok SectionFamilies.RSRC else ok 0#u8) = ok f at run
    rw [starts rsrc (by simp [Array.make,rsrc]) p] at run
    simp only [bind_tc_ok,ite_true] at run
    rw [← ok_inj run]; unfold Has; decide +kernel

/-- The other marks take nothing away. -/
theorem section_flags {s bytes : Slice Std.U8} {x : bald_coff_types.SectionHeader} {f : SectionFamilies} (run : SectionFamilies.of_section s x bytes = ok f) :
    Flagged f s.val := by
  unfold SectionFamilies.of_section at run
  obtain ⟨f₀,one,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨f₁,two,run⟩ := back run
  have flags : Flagged f₁ s.val := by
    refine (of_flags one).more fun family h => ?_
    split at two
    · obtain ⟨_,_,two⟩ := back two
      split at two
      · exact insert_exact two family (.inl h)
      · rw [← ok_inj two]; exact h
    · rw [← ok_inj two]; exact h
  obtain ⟨_,_,run⟩ := back run
  split at run
  · obtain ⟨_,_,run⟩ := back run
    obtain ⟨_,_,run⟩ := back run
    split at run
    · rw [← ok_inj run]; exact flags
    obtain ⟨_,_,run⟩ := back run
    obtain ⟨_,_,run⟩ := back run
    split at run
    · rw [← ok_inj run]; exact flags
    obtain ⟨_,_,run⟩ := back run
    split at run
    · exact flags.more fun family h => insert_exact run family (.inl h)
    · rw [← ok_inj run]; exact flags
  · rw [← ok_inj run]; exact flags

theorem note_flags {n m : SectionNotes} {i : Std.U32} {x : bald_coff_types.SectionHeader} {s data : Slice Std.U8} (run : SectionNotes.note n i x s data = ok m) :
    (∀ l, Flagged n.families l → Flagged m.families l) ∧ Flagged m.families s.val := by
  suffices ∃ f, Flagged f s.val ∧ SectionFamilies.insert n.families f = ok m.families by
    obtain ⟨f,flags,all⟩ := this
    exact ⟨fun l h => h.more fun family h => insert_exact all family (.inl h),flags.more fun family h => insert_exact all family (.inr h)⟩
  unfold SectionNotes.note at run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨f,own,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨g,all,run⟩ := back run
  refine ⟨f,section_flags own,?_⟩
  suffices m.families = g by rw [this]; exact all
  clear own all
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨⟨_,_⟩,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  split at run
  · obtain ⟨_,_,run⟩ := back run
    rw [← ok_inj run]
  · rw [← ok_inj run]

#print axioms of_flags
#print axioms insert_exact
#print axioms note_flags
end CoffFamilies
