import RelrElf

/-! Bounded string-table scanning shared by the object, dynamic and
GNU archive readers. Offsets and names are byte-based. -/
namespace Relr.Elf

/-- Find the first terminating NUL in the remainder of this table.
The decreasing argument is the number of bytes left in the table. -/
def terminator (b : ByteArray) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n+1 => if bytes b p = 0 then some p else terminator b (p+1) n

theorem terminator_iff (b : ByteArray) (start room last : Nat) :
    terminator b start room = some last ↔
    start ≤ last ∧ last < start + room ∧ bytes b last = 0 ∧
      ∀ j, start ≤ j → j < last → bytes b j ≠ 0 := by
  induction room generalizing start with
  | zero =>
    simp only [terminator,reduceCtorEq,Nat.add_zero,false_iff]
    rintro ⟨lo,hi,_⟩
    omega
  | succ n ih =>
    rw [terminator]
    split
    · rename_i zero
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _,by omega,zero,by intros; omega⟩
      · rintro ⟨lo,_,_,prior⟩
        have no := prior start (Nat.le_refl _)
        omega
    · rename_i nonzero
      rw [ih]
      constructor
      · rintro ⟨lo,hi,endAt,prior⟩
        refine ⟨by omega,by omega,endAt,?_⟩
        intro j left right
        rcases Nat.eq_or_lt_of_le left with rfl | less
        · exact nonzero
        exact prior j less right
      · rintro ⟨lo,hi,endAt,prior⟩
        have ne : start ≠ last := fun e => nonzero (e.symm ▸ endAt)
        exact ⟨by omega,by omega,endAt,fun j left => prior j (by omega)⟩

end Relr.Elf
