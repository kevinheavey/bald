import SystemLinkInput

/-! Where the Lean linker finds the processor features of an x86-64 object: in its property notes. -/
namespace ObjectFeatures
open SystemLink Relr.Elf Relr.Elf.Objects

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {y : β} : (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => exact ⟨fun h => (by cases h),fun ⟨_,h,_⟩ => (by cases h)⟩
  | ok a => exact ⟨fun h => ⟨a,rfl,h⟩,fun ⟨_,h,g⟩ => by cases h; exact g⟩

/-- A section holds the feature bits of its object. -/
def Holds (s : Contribution) : Prop := s.kind = 7 ∧ s.alloc = true ∧ s.name = propertyName

private theorem united {b : ByteArray} (bit : Nat) : ∀ (rows : List (Contribution × Section)) (n : Nat),
    (rows.foldl (init := n) fun n (s,raw) =>
      if s.kind == 7 && s.alloc && s.name == propertyName then n ||| (Machine.x86.property.elim 0 fun p => featureBits .x86 b p raw.start raw.size) else n).testBit bit = true ↔
    n.testBit bit = true ∨ ∃ x ∈ rows, Holds x.1 ∧ (featureBits .x86 b 0xc0000002 x.2.start x.2.size).testBit bit = true := by
  intro rows
  induction rows with
  | nil => simp
  | cons x rows ih =>
    intro n
    rw [List.foldl_cons,ih]
    by_cases h : Holds x.1
    · have : (x.1.kind == 7 && x.1.alloc && x.1.name == propertyName) = true := by simp [h.1,h.2.1,h.2.2]
      simp only [this,ite_true,Nat.testBit_or,Bool.or_eq_true,List.mem_cons,exists_eq_or_imp,h,true_and,or_assoc]
      rfl
    · have : (x.1.kind == 7 && x.1.alloc && x.1.name == propertyName) = false := by
        rw [Bool.eq_false_iff]; intro all
        simp only [Bool.and_eq_true,beq_iff_eq] at all
        exact h ⟨all.1.1,all.1.2,all.2⟩
      simp [this,h]

/-- **An object has a feature exactly if one of its property sections does.** The sections of the object and the headers of the file have the same order. -/
theorem features_of {b : ByteArray} {o : ObjectFile} (ok : ObjectFile.decode b = .ok o) (x86 : o.machine = .x86) : ∃ i,
    Machine.x86.format.readInfo 1 Machine.x86.code b = .ok i ∧ ∀ bit, o.features.testBit bit = true ↔
      ∃ x ∈ o.sections.toList.zip i.sections.toList, Holds x.1 ∧ (featureBits .x86 b 0xc0000002 x.2.start x.2.size).testBit bit = true := by
  unfold ObjectFile.decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m machine
  obtain ⟨i,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  obtain ⟨sections,_,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,_,ok⟩ := bind_ok.mp ok
  split at ok
  all_goals
    repeat obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    cases x86
    exact ⟨i,info,fun bit => (united bit _ 0).trans (by simp)⟩

#print axioms features_of
end ObjectFeatures
