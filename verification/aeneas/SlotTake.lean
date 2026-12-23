import Straight
import MachoIncrSlots

/-! An entry of a stub or GOT section goes to the first multiple of its width that is free. -/
open Aeneas Aeneas.Std Result bald_macho_incr_slots
namespace SlotTake
set_option linter.unusedSimpArgs false

/-- The bytes from `old` to the next multiple of `width`. -/
def padding (old width : Nat) : Nat := (width - old % width) % width

theorem round_up (old width : Nat) (pos : 0 < width) : UScalar.roundUp old width = old + padding old width := by
  have split := Nat.div_add_mod old width
  have lt := Nat.mod_lt old pos
  have e : old + padding old width = width * ((old + width - 1) / width) := by
    unfold padding
    by_cases z : old % width = 0
    · rw [z,Nat.sub_zero,Nat.mod_self]
      have : (old + width - 1) / width = old / width := by
        rw [Nat.div_eq_iff pos]
        constructor <;> (have := Nat.mul_comm width (old / width); omega)
      rw [this]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      have : (old + width - 1) / width = old / width + 1 := by
        rw [Nat.div_eq_iff pos]
        constructor <;> (have := Nat.mul_comm width (old / width); rw [Nat.add_mul] at *; omega)
      rw [this,Nat.mul_add]; omega
  exact e.symm

/-- An entry is taken exactly when it fits after its padding. A refusal leaves the cursor. -/
theorem take_entry_exact (cursor addr size width : Std.U64) (pos : 0 < width.val)
    (held : cursor.val ≤ size.val) (small : size.val + 2 * width.val < 2 ^ 64) (mapped : addr.val + size.val < 2 ^ 64) :
    ∃ entry after, take_entry cursor addr size width = ok (entry,after) ∧
      if cursor.val + padding cursor.val width.val + width.val ≤ size.val then
        ∃ start, entry = some start ∧ start.val = addr.val + cursor.val + padding cursor.val width.val ∧
          after.val = cursor.val + padding cursor.val width.val + width.val
      else entry = none ∧ after = cursor := by
  have less : padding cursor.val width.val < width.val := Nat.mod_lt _ pos
  have round := round_up cursor.val width.val pos
  have top : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
  obtain ⟨at_,step,av⟩ : ∃ at_, core.num.U64.next_multiple_of cursor width = ok at_ ∧
      at_.val = cursor.val + padding cursor.val width.val := by
    have spec := UScalar.checked_next_multiple_of_spec cursor width
    unfold core.num.U64.next_multiple_of UScalar.next_multiple_of
    cases h : UScalar.checked_next_multiple_of cursor width with
    | some n => rw [h] at spec; exact ⟨n,rfl,spec.2.trans round⟩
    | none =>
      rw [h] at spec
      have m : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max]; omega
      rcases spec with z | far
      · omega
      · rw [round,m] at far; omega
  obtain ⟨last,add,wadd,lv⟩ := Straight.plus64 at_ width (by omega)
  unfold take_entry
  simp only [step,add,wadd,bind_ok,lift]
  by_cases fits : cursor.val + padding cursor.val width.val + width.val ≤ size.val
  · obtain ⟨start,sum,wsum,sv⟩ := Straight.plus64 addr at_ (by omega)
    rw [ite_eq_right (show ¬ last > size by change ¬ size.val < last.val; omega)]
    simp only [sum,wsum,bind_ok]
    exact ⟨_,_,rfl,by rw [ite_eq_left fits]; exact ⟨start,rfl,by omega,by omega⟩⟩
  · rw [ite_eq_left (show last > size by change size.val < last.val; omega)]
    exact ⟨_,_,rfl,by rw [ite_eq_right fits]; exact ⟨rfl,rfl⟩⟩

/-- The entry after a taken one follows it directly. -/
theorem take_entry_next (cursor addr size width : Std.U64) (pos : 0 < width.val)
    (held : cursor.val ≤ size.val) (small : size.val + 2 * width.val < 2 ^ 64) (mapped : addr.val + size.val < 2 ^ 64)
    {start after : Std.U64} (first : take_entry cursor addr size width = ok (some start,after)) :
    ∃ entry last, take_entry after addr size width = ok (entry,last) ∧
      if after.val + width.val ≤ size.val then
        ∃ next, entry = some next ∧ next.val = start.val + width.val ∧ last.val = after.val + width.val
      else entry = none ∧ last = after := by
  obtain ⟨entry,after',run,exact⟩ := take_entry_exact cursor addr size width pos held small mapped
  rw [first] at run
  obtain ⟨rfl,rfl⟩ : some start = entry ∧ after = after' := by simpa using run
  split at exact
  · obtain ⟨s,same,sv,av⟩ := exact
    cases same
    have aligned : padding after.val width.val = 0 := by
      have r := round_up cursor.val width.val pos
      have : after.val = width.val * ((cursor.val + width.val - 1) / width.val + 1) := by
        rw [Nat.mul_add,av,← r,UScalar.roundUp,Nat.mul_one]
      rw [padding,this,Nat.mul_mod_right,Nat.sub_zero,Nat.mod_self]
    have := take_entry_exact after addr size width pos (by omega) small mapped
    rw [aligned] at this
    obtain ⟨e,l,ran,rest⟩ := this
    refine ⟨e,l,ran,?_⟩
    simp only [Nat.add_zero] at rest
    split at rest
    · rename_i fits
      obtain ⟨n,en,nv,lv⟩ := rest
      rw [ite_eq_left fits]; exact ⟨n,en,by omega,lv⟩
    · rename_i full
      rw [ite_eq_right full]; exact rest
  · exact absurd exact.1 (by simp)

#print axioms take_entry_exact
#print axioms take_entry_next

end SlotTake
