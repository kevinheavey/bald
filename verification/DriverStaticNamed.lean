import ContentsStage
import DriverOpenStatic
import StaticNoDynamic

/-! Stream 126. With equal startup endpoints the static reader takes neither
relocation source. Other writers may change even loaded bytes between the
header writer's image and the file used by the contents claim. -/
namespace DriverStaticNamed
open SystemLink.Meaning SystemLink.Stages DriverOpenStatic
open Relr.Elf LinkReference LinkRoutes

variable {b c : ByteArray} {p : Selection} {w : Places} {f : File}

/-- The ELF header, the program table, and (only for extended numbering)
the section count in section zero. Offsets come from the original file. -/
def protectedByte (b : ByteArray) (i : Nat) : Prop :=
  i < 64 ∨
  (number b 32 8 ≤ i ∧ i < number b 32 8 + 56 * number b 56 2) ∨
  (number b 40 8 ≠ 0 ∧ number b 60 2 = 0 ∧
    number b 40 8 + 32 ≤ i ∧ i < number b 40 8 + 40)

private theorem field (same : Same (protectedByte b) b c) {pos n : Nat}
    (inside : ∀ i, pos ≤ i → i < pos+n → protectedByte b i) :
    number c pos n = number b pos n := by
  unfold number Relr.Store.read
  congr 1
  apply List.map_congr_left
  intro j mem
  have lt := List.mem_range.mp mem
  have eq := same.2 (pos+j) (inside _ (Nat.le_add_right ..) (Nat.add_lt_add_left lt _))
  have size := same.1
  unfold bytes
  by_cases h : pos+j < b.size
  · have k : pos+j < c.size := size ▸ h
    rw [dite_eq_left h,dite_eq_left k]
    rw [Array.getElem?_eq_getElem (show pos+j < b.data.size from h),
      Array.getElem?_eq_getElem (show pos+j < c.data.size from k)] at eq
    exact congrArg UInt8.toNat (Option.some.inj eq).symm
  · rw [dite_eq_right h,dite_eq_right (show ¬pos+j < c.size from size ▸ h)]

attribute [local irreducible] number in
theorem transfer (h : Headers b) (same : Same (protectedByte b) b c) : Headers c := by
  have elf (i n : Nat) (fits : i+n ≤ 64) : number c i n = number b i n :=
    field same fun _ _ hi => .inl (Nat.lt_of_lt_of_le hi fits)
  have size := same.1.symm
  have stride := (of_decide_eq_true h.bounded).2.1
  have rows : loads c = loads b := by
    unfold loads
    rw [elf 56 2 (by decide)]
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    let start := number b 32 8 + i*56
    have bound : start + 56 ≤ number b 32 8 + 56 * number b 56 2 := by
      unfold start
      rw [Nat.add_assoc,← Nat.succ_mul,Nat.mul_comm i.succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
    have row (off n : Nat) (fits : off+n ≤ 56) :
        number c (start+off) n = number b (start+off) n :=
      field same fun _ lo hi => .inr (.inl (by
        rw [Nat.add_assoc] at hi
        exact ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) lo),
          Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.add_le_add_left fits _) bound)⟩))
    simp only [readProgram,elf 32 8 (by decide),elf 54 2 (by decide),stride,header]
    congr 1
    · congr 1
      · exact row 0 4 (by decide)
      · exact row 8 8 (by decide)
      · exact row 16 8 (by decide)
      · exact row 32 8 (by decide)
      · exact row 40 8 (by decide)
    · exact row 4 4 (by decide)
    · exact row 48 8 (by decide)
    · exact row 24 8 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,size.symm ▸ h.size⟩
  · rw [elf 0 8 (by decide),h.magic]
  · rw [elf 18 2 (by decide),h.machine]
  · unfold Stripped.bounded
    rw [size,elf 54 2 (by decide),elf 32 8 (by decide),elf 56 2 (by decide)]
    exact h.bounded
  · unfold SectionsFit
    rw [size,elf 40 8 (by decide),elf 60 2 (by decide)]
    by_cases absent : number b 40 8 = 0
    · exact .inl absent
    by_cases extended : number b 60 2 = 0
    · rw [field same (pos := number b 40 8 + 32) (n := 8)
        (fun _ lo hi => .inr (.inr ⟨absent,extended,lo,hi⟩))]
      exact h.sections
    · simpa only [SectionsFit,ite_eq_right extended] using h.sections
  · rw [rows]
    exact h.static
  · rw [rows,size]
    exact h.extent
  · rw [rows]
    exact h.apart

/-- Successful opening with this range rules out PT_DYNAMIC as well as
startup entries, independently of the contents zone or the slot list. -/
theorem namedOfOpen (s : Spots) {a : Nat} (start : w.startup = some (a,a))
    (opened : File.open b w.startup = .ok f) : s.Named ⟨p,w,f⟩ := by
  rw [start] at opened
  have empty := (StaticNoDynamic.startup opened).2.2.2 rfl
  intro e mem
  change e ∈ f.view.entries at mem
  rw [empty] at mem
  contradiction

/-- The type of ContentsClaim.named. Only the startup endpoints are
needed from the stage contracts once the final file has opened. -/
theorem named {zone : Selection → Places → Nat → Prop}
    {before : Selection → (Section → Bool) → Places → Spots → Prop}
    {rest : Selection → Places → ByteArray → Prop}
    {apply : Selection → (Section → Bool) → Places → Spots → ByteArray → Option ByteArray}
    (startup : ∀ (p : Selection) (kept : Section → Bool) (w : Places) (s : Spots),
      before p kept w s → ∃ a, w.startup = some (a,a)) :
    ∀ p kept w s old new (f : File), before p kept w s → apply p kept w s old = some new →
      Same (zone p w) new f.bytes → rest p w f.bytes → File.open f.bytes w.startup = .ok f →
      Spots.Named ⟨p,w,f⟩ s := by
  intro p kept w s old new f ready _ _ _ opened
  obtain ⟨_,start⟩ := startup p kept w s ready
  exact namedOfOpen s start opened

/-- Construct the actual opened file after a sequence of stores. There
is no assumption of reader success, entry equality or a supplied view. -/
theorem written (h : Headers b) (ws : Stores)
    (outside : ∀ x ∈ ws, ¬protectedByte b x.1) {a : Nat} (start : w.startup = some (a,a)) :
    ∃ f, File.open (write b ws) w.startup = .ok f ∧ f.bytes = write b ws ∧
      f.view.entries = [] ∧ ∀ s : Spots, s.Named ⟨p,w,f⟩ := by
  have same : Same (protectedByte b) b (write b ws) := by
    refine ⟨(DriverOpenStatic.write_size ..).symm,?_⟩
    intro i hi
    suffices ∀ c : ByteArray, c.data[i]? = (write c ws).data[i]? from this b
    intro c
    induction ws generalizing c with
    | nil => rfl
    | cons x xs ih =>
      have ne : x.1 ≠ i := fun eq => outside x List.mem_cons_self (eq.symm ▸ hi)
      exact Eq.trans (by simp [store,ne] : c.data[i]? = (store c x).data[i]?)
        (ih (fun y mem => outside y (List.mem_cons_of_mem _ mem)) (store c x))
  obtain ⟨f,opened,bytes,view⟩ := (transfer h same).opened a
  rw [← start] at opened
  exact ⟨f,opened,bytes,view.2.2.2,fun s => namedOfOpen s start opened⟩

#print axioms transfer
#print axioms named
#print axioms written
end DriverStaticNamed
