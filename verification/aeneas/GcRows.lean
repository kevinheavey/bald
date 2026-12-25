import LiveJoin

/-! Stage 82: the relocations that stage 79 reads for a section name the same symbols as the tables of the file, in any of their forms. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
variable {σ : Type} [bald_output_apply_types.Foreign σ]

private theorem value_append (xs ys : List Nat) : Relr.value (xs ++ ys) = Relr.value xs + 256^xs.length * Relr.value ys := by
  induction xs with
  | nil => simp [Relr.value]
  | cons x xs ih => simp only [List.cons_append,Relr.value,ih,List.length_cons,Nat.pow_succ]; ring

/-- The upper half of a field. -/
theorem number_high (b : ByteArray) (p : Nat) : number b p 8 / 2^32 = number b (p+4) 4 := by
  have cut : Relr.Store.read (bytes b) p 8 = Relr.Store.read (bytes b) p 4 ++ Relr.Store.read (bytes b) (p+4) 4 := by
    have : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := by decide
    simp [Relr.Store.read,this,List.map_map,Function.comp_def,Nat.add_assoc]
  have low := (Metadata.number_octets b p 4).1
  unfold number at low ⊢
  rw [cut,value_append,Relr.Store.read_length]
  omega

private theorem table_uses {c : ByteArray} {t : Objects.Section} (kind : t.kind = 4) {n : Nat} :
    (∃ p ∈ offsetsOf [t], number c (p+12) 4 = n) ↔ n ∈ Edited.symbolsOf c t := by
  simp [offsetsOf,Edited.symbolsOf,kind]

/-- The symbols of a section's rows after the reference has written its tables out, and those of its tables before. -/
theorem expanded_uses {b c : ByteArray} {f g : FileInfo} (ok : StaticRelocations.expand b f = .ok (c,g))
    (rela : ∀ t ∈ g.sections.toList, t.relocations = true → t.kind = 4) {s s' : Objects.Section}
    (same : s'.index = s.index) (n : Nat) : (∃ p ∈ rowOffsets g s', number c (p+12) 4 = n) ↔
      ∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = s.index ∧ n ∈ Edited.symbolsOf b q := by
  have rows : (∃ p ∈ rowOffsets g s', number c (p+12) 4 = n) ↔ ∃ t ∈ g.sections.toList, t.relocations = true ∧ t.info = s.index ∧ n ∈ Edited.symbolsOf c t := by
    unfold rowOffsets tablesFor offsetsOf
    simp only [List.mem_flatMap,List.mem_filter,Bool.and_eq_true,beq_iff_eq,same]
    constructor
    · rintro ⟨p,⟨t,⟨mt,info,rel⟩,mp⟩,is⟩
      exact ⟨t,mt,rel,info,(table_uses (rela t mt rel)).mp ⟨p,by simpa [offsetsOf] using mp,is⟩⟩
    · rintro ⟨t,mt,rel,info,used⟩
      obtain ⟨p,mp,is⟩ := (table_uses (rela t mt rel)).mpr used
      exact ⟨p,⟨t,⟨mt,info,rel⟩,by simpa [offsetsOf] using mp⟩,is⟩
  rw [rows]
  unfold StaticRelocations.expand at ok
  dsimp only at ok
  split at ok
  · cases ok; rfl
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨decoded,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨g',_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,uses,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨one,two⟩ := Prod.mk.inj (Except.ok.inj ok)
    rw [one,two] at uses
    have uses : StaticRelocations.sameUses b c f g = true := by
      by_contra no
      unfold need at uses
      rw [ite_eq_right no] at uses
      cases uses
    unfold StaticRelocations.sameUses at uses
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at uses
    obtain ⟨size,all⟩ := uses
    have pair (i : Nat) (hf : i < f.sections.size) (hg : i < g.sections.size) : (f.sections[i],g.sections[i]) ∈ f.sections.toList.zip g.sections.toList := by
      refine List.mem_iff_getElem.mpr ⟨i,by simp [size,hf],by simp⟩
    constructor
    · rintro ⟨t,mt,rel,info,used⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mt
      simp only [Array.length_toList] at hi
      have one := all _ (pair i (by omega) hi)
      simp only [Array.getElem_toList] at rel info used ⊢
      have rel' : f.sections[i].relocations = true := one.1.2.symm.trans rel
      simp only [rel',Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at one
      exact ⟨f.sections[i],by simp,rel',one.2.1.symm.trans info,by rw [← one.2.2]; exact used⟩
    · rintro ⟨q,mq,rel,info,used⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mq
      simp only [Array.length_toList] at hi
      have one := all _ (pair i hi (by omega))
      simp only [Array.getElem_toList] at rel info used ⊢
      simp only [rel,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at one
      exact ⟨g.sections[i]'(by omega),by simp,one.1.2,one.2.1.trans info,by rw [one.2.2]; exact used⟩

/-- `rows` in `Agrees`, for what stage 79 says about a loaded section. -/
theorem Reads.uses {u : Parsed σ} {b : ByteArray} {f : FileInfo} (h : Reads u b f) {c : ByteArray} {g : FileInfo}
    (ok : StaticRelocations.expand b f = .ok (c,g)) (rela : ∀ t ∈ g.sections.toList, t.relocations = true → t.kind = 4)
    {s' : Objects.Section} (ms : s' ∈ g.sections.toList) (loaded : s'.flags &&& 2 ≠ 0) (plain : s'.flags &&& 0x800 = 0) (n : Nat) :
    (∃ r ∈ u.rows s'.index, r.r_info.val / 2^32 = n) ↔ ∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = s'.index ∧ n ∈ Edited.symbolsOf b q := by
  rw [← expanded_uses ok rela (s := s') rfl n]
  have both := h.relocations c g ok s' ms loaded plain
  revert both
  generalize u.rows s'.index = rs
  generalize rowOffsets g s' = ps
  intro both
  induction both with
  | nil => simp
  | cons one _ ih =>
    simp only [List.mem_cons,exists_eq_or_imp]
    refine or_congr ?_ ih
    rw [one.2.1,number_high]

#print axioms expanded_uses
#print axioms Reads.uses
end BaldStage
