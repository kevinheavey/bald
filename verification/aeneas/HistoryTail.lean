import HistoryBounds

/-! Prove the two possible origins of a spare RELR byte for arbitrary
slice lengths, including a reset that coincides with inheritance. -/
open Aeneas Aeneas.Std Result history
namespace Evidence

def Fresh (active spare : Nat) : Prop :=
  active ≠ 0 ∧ active + 65536 = spare

/-- X29. A checked overflow can never create a new slot. -/
theorem admission (active spare : Std.U64) (inherited cleared : Bool) :
    relr.admit active spare inherited cleared ⦃ b =>
      b ↔ inherited ∨ (Fresh active.val spare.val ∧ cleared) ⦄ := by
  unfold relr.admit Fresh
  have bound : spare.val ≤ Std.U64.max := by scalar_tac
  cases inherited
  · rcases add active 65536#u64 with ⟨ha,hs⟩|⟨n,ha,hn⟩
    · have bad : active.val + 65536 ≠ spare.val := by scalar_tac
      simp [lift, ha, bad, core.option.PartialEqOption.eq]
    · have h : core.option.PartialEqOption.eq core.cmp.PartialEqU64 (some n) (some spare) =
          ok (decide (n = spare)) := rfl
      have eq : n.val = active.val + 65536 := hn
      simp [lift, ha]
      split_ifs <;> simp_all
  · simp

abbrev Octets := Slice Std.U8

theorem compared (old : Option Octets) (now : Octets) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) old (some now) =
      ok (decide (old.map Slice.val = some now.val)) := by
  cases old with
  | none => rfl
  | some prior =>
    change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 prior now = _
    rw [core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    apply Bool.eq_iff_iff.mpr
    have same : Function.Injective (fun u : Std.U8 => u.val) :=
      fun _ _ eq => UScalar.eq_of_val_eq eq
    simp [((List.map_injective_iff.mpr same).eq_iff)]

def Zero (xs : List Std.U8) : Prop := ∀ x ∈ xs, x = 0#u8

/-- X30. Inheritance requires equality of every byte and of the lengths.
The short circuit does not rely on an unchecked cleared flag. -/
theorem checked (active : Std.U64) (spare : Octets) (old : Option Octets) :
    relr.checked_tail active spare old ⦃ b =>
      b ↔ old.map Slice.val = some spare.val ∨
        (Fresh active.val spare.val.length ∧ Zero spare.val) ⦄ := by
  simp only [relr.checked_tail,compared,lift,bind_ok,core.slice.Slice.iter]
  have len : (UScalar.cast .U64 (Slice.len spare)).val = spare.val.length := by
    rw [widen]
    simp [Slice.len]
  by_cases h : old.map Slice.val = some spare.val
  · simp only [h, decide_true, ite_true, bind_ok]
    apply WP.spec_mono (admission _ _ _ _)
    intro b hb
    simp_all
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
    rw [core.slice.iter.IteratorSliceIter.all_eq _ () (fun b => decide (b = 0#u8)) (by intro b; rfl)]
    simp only [bind_ok,uncurry]
    apply WP.spec_mono (admission _ _ _ _)
    intro b hb
    simp [h,hb,len,Zero,List.all_eq_true]

#print axioms admission
#print axioms checked
end Evidence
