import MachoLinkRelocRecord

/-! What the reference's `fold` did with the first records of a table that it
accepts. -/
open MachoLink MachoLink.Reloc
namespace MachoRelocRows

/-- The addend that is known before a record. -/
def Known (before : Before) (value : Int) : Prop :=
  (before = .nothing ∧ value = 0) ∨ ∃ o, before = .addend o value

variable {arch : Arch} {n : Numbering} {size : Nat}

/-- A record that is no ADDEND, alone or with the one after it. -/
theorem first {before : Before} {value : Int} (known : Known before value) {r : Record} {rest : List Record} {fs : List MachoLink.Fixup}
    (single : ¬(arch ≠ .x64 ∧ r.code = ADDEND)) (h : fold arch n size before (r :: rest) = .ok fs) :
    ∃ t, n.target r = .ok t ∧
      ((r.code ≠ subtractor arch ∧ ∃ tail, fold arch n size .nothing rest = .ok tail ∧
          fs = ⟨r.offset,⟨r.code,2^r.length,r.pcrel,none⟩,t,value⟩ :: tail) ∨
        (r.code = subtractor arch ∧ ∃ m rest' u tail, rest = m :: rest' ∧ m.code = 0 ∧ m.offset = r.offset ∧ m.length = r.length ∧
          n.target m = .ok u ∧ fold arch n size .nothing rest' = .ok tail ∧
          fs = ⟨m.offset,⟨0,2^m.length,false,some t⟩,u,value⟩ :: tail)) := by
  -- The second half of a pair.
  have half (offset length : Nat) (t : Target) (h : fold arch n size (.minus offset length value t) rest = .ok fs) :
      ∃ m rest' u tail, rest = m :: rest' ∧ m.code = 0 ∧ m.offset = offset ∧ m.length = length ∧
        n.target m = .ok u ∧ fold arch n size .nothing rest' = .ok tail ∧
        fs = ⟨m.offset,⟨0,2^m.length,false,some t⟩,u,value⟩ :: tail := by
    cases rest with
    | nil => rw [fold.eq_def] at h; cases h
    | cons m rest' =>
      rw [fold.eq_def] at h; dsimp only at h
      split at h
      · cases h
      · obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
        obtain ⟨u,named,h⟩ := CoreLink.bind_ok.mp h
        obtain ⟨test,h⟩ := require_then h
        obtain ⟨tail,more,h⟩ := CoreLink.bind_ok.mp h
        cases h
        simp only [Bool.and_eq_true,beq_iff_eq] at test
        exact ⟨m,rest',u,tail,rfl,test.1.1,test.1.2,test.2,named,more,rfl⟩
  rcases known with ⟨rfl,rfl⟩ | ⟨o,rfl⟩
  · rw [fold.eq_def] at h; dsimp only at h; rw [ite_eq_right single] at h
    obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨t,named,h⟩ := CoreLink.bind_ok.mp h
    refine ⟨t,named,?_⟩
    split at h
    · rename_i sub
      exact .inr ⟨sub,half _ _ _ h⟩
    · rename_i sub
      obtain ⟨tail,more,h⟩ := CoreLink.bind_ok.mp h
      cases h
      exact .inl ⟨sub,tail,more,rfl⟩
  · rw [fold.eq_def] at h; dsimp only at h; rw [ite_eq_right single] at h
    obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨t,named,h⟩ := CoreLink.bind_ok.mp h
    refine ⟨t,named,?_⟩
    obtain ⟨_,h⟩ := require_then h
    split at h
    · rename_i sub
      exact .inr ⟨sub,half _ _ _ h⟩
    · rename_i sub
      obtain ⟨tail,more,h⟩ := CoreLink.bind_ok.mp h
      cases h
      exact .inl ⟨sub,tail,more,rfl⟩

/-- An ADDEND states the addend of the next record, which is no ADDEND. -/
theorem stated {r : Record} {rest : List Record} {fs : List MachoLink.Fixup} (addend : arch ≠ .x64 ∧ r.code = ADDEND)
    (h : fold arch n size .nothing (r :: rest) = .ok fs) :
    ∃ m rest', rest = m :: rest' ∧ ¬(arch ≠ .x64 ∧ m.code = ADDEND) ∧
      fold arch n size (.addend r.offset (signed24 r.number)) (m :: rest') = .ok fs := by
  rw [fold.eq_def] at h; dsimp only at h; rw [ite_eq_left addend] at h
  split at h
  · cases h
  · cases rest with
    | nil => rw [fold.eq_def] at h; cases h
    | cons m rest' =>
      refine ⟨m,rest',rfl,?_,h⟩
      intro again
      rw [fold.eq_def] at h; dsimp only at h; rw [ite_eq_left again] at h
      cases h

end MachoRelocRows
