import RelrSettlement
import RelrPublish

/-! X01 and X02. Start from two arbitrary addresses, including duplicates
and unsorted inputs. Check every byte written and the exact loader order. -/
open Aeneas Aeneas.Std Result layout.bald_elf_types bald_elf_relr
namespace Relr.Extracted
open History

private theorem twoWords (w a b : Nat) (hw : w = 4 ∨ w = 8)
    (ha : a < 256 ^ w) (hb : b < 256 ^ w) :
    (Relr.encode w (pairOrder a b)).length ≤ 2 := by
  apply Nat.le_trans (Relr.reservation w hw _ ?_)
  · unfold pairOrder; split <;> simp
  · intro x hx
    rw [← orderedPair, canonical_mem] at hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption

/-- Replay the test's exact reservation on the borrowed encoding. The section
length supplied to the writer can independently include padding. -/
def borrowedAttempt (arch : Arch) (file : Slice Std.U8) (p : Placement) :
    Result (Report × Slice Std.U8) := do
  let enc ← bald_elf_relr.encode p.sites (elfClass arch)
  let settled ← layout.borrowed arch enc.1.deref
  match settled with
  | none => fail .panic
  | some table =>
    let data ← layout.SettledTableSharedASliceU64.words table
    let size ← layout.EntrySize.of arch
    let width ← layout.EntrySize.bytes size
    let status ← relr_writer.section file (oneSection p.offset p.bytes width) ⟨some 0#usize⟩ (some data)
    ok (match status.1 with | .Ok () => .published | .Err _ => .rejected, status.2)

private theorem publishBorrowed (arch : Arch) (file : Slice Std.U8) (p : Placement)
    (valid : Valid (elfClass arch) p)
    (lengthBound : (canonicalWords (elfClass arch) p).length ≤ (2^63 - 1) / 8)
    (fits : (canonicalWords (elfClass arch) p).length * (wordBytes (elfClass arch)).val ≤
      p.bytes.val ∧ p.otherFit) :
    borrowedAttempt arch file p ⦃ r =>
      (r.1, r.2.val.map UScalar.val) = predictPass (elfClass arch) (file.val.map UScalar.val) p ⦄ := by
  unfold borrowedAttempt
  apply WP.spec_bind (encodeSites _ _ valid.1)
  rintro ⟨v, _⟩ ⟨_, _, eq⟩
  have data : v.deref.val.map UScalar.val = canonicalWords (elfClass arch) p := by
    simpa [alloc.vec.Vec.deref, canonicalWords] using eq
  have bound : v.deref.val.length ≤ (2^63 - 1) / 8 := by
    rw [← List.length_map (f := UScalar.val), data]
    exact lengthBound
  simp only [borrowedTable arch v.deref bound, layout.SettledTableSharedASliceU64.words,
    entryWidth, layout.EntrySize.bytes, bind_ok]
  apply WP.spec_bind (publishWords _ file p v.deref data fits)
  rintro ⟨status, out⟩ post
  exact (WP.spec_ok _).mpr post

theorem pairSection (arch : Arch) (a b : Std.U64) (pad : Bool) (file : Slice Std.U8)
    (room : 32 ≤ file.val.length) (even : a.val % 2 = 0 ∧ b.val % 2 = 0)
    (fit : a.val < 256 ^ (wordBytes (elfClass arch)).val ∧
           b.val < 256 ^ (wordBytes (elfClass arch)).val) :
    let w := (wordBytes (elfClass arch)).val
    let xs := pairOrder a.val b.val
    let words := Relr.encode w xs
    let bytes := (words.length + pad.toNat) * w
    let p : Placement := ⟨Slice.from [a,b] (by scalar_tac), 8#u64, ⟨BitVec.ofNat 64 bytes⟩, true⟩
    borrowedAttempt arch file p ⦃ r =>
      r.1 = .published ∧ words.length ≤ 2 ∧
      r.2.val.map UScalar.val = (file.val.map UScalar.val).take 8 ++
        serialize w false (words ++ List.replicate pad.toNat 1) ++
        (file.val.map UScalar.val).drop (8 + bytes) ∧
      readWire w false (((r.2.val.map UScalar.val).drop 8).take bytes) = xs ⦄ := by
  intro w xs words bytes p
  have width : w = 4 ∨ w = 8 := by unfold w; cases elfClass arch <;> decide
  have pos : 0 < w := by omega
  have count : words.length ≤ 2 := twoWords w _ _ width fit.1 fit.2
  have small : bytes ≤ 24 := by
    unfold bytes
    cases pad <;> rcases width with h | h <;> rw [h] <;> simp [Bool.toNat] <;> omega
  have capacity : p.bytes.val = bytes := Nat.mod_eq_of_lt (by omega)
  have sites : p.sites.val = [a,b] := rfl
  have canon : canonical (p.sites.val.map UScalar.val) = xs := by
    rw [sites]; exact orderedPair _ _
  have encoded : canonicalWords (elfClass arch) p = words := by
    rw [canonicalWords, canon]
  have valid : Valid (elfClass arch) p := by
    refine ⟨by simp [sites, even], ?_⟩
    rw [encoded]
    change words.length * w < 2^64
    rcases width with h | h <;> rw [h] <;> omega
  have fits : ∀ x ∈ p.sites.val, x.val < 256 ^ w := by
    rw [sites, List.forall_mem_cons, List.forall_mem_singleton]
    exact fit
  have offset : p.offset.val = 8 := rfl
  have space : words.length * w ≤ bytes :=
    Nat.mul_le_mul_right w (Nat.le_add_right _ _)
  have quotient : bytes / w = words.length + pad.toNat := Nat.mul_div_cancel _ pos
  have aligned : bytes % w = 0 := Nat.mul_mod_left _ _
  have endPos : 8 + bytes ≤ file.val.length := by omega
  have other : p.otherFit = true := rfl
  apply WP.spec_mono (publishBorrowed arch file p valid
    (by rw [encoded]; omega) (by rw [encoded, capacity]; exact ⟨space, other⟩))
  intro r eq
  have read : r.1 = .published → readWire w false (((r.2.val.map UScalar.val).drop 8).take bytes) =
      xs := by
    intro success
    rw [success] at eq
    have h := readPrediction _ _ _ valid fits _ eq
    rw [offset, capacity, canon] at h
    exact h
  unfold predictPass at eq
  simp only [encoded, capacity, offset, other, show (wordBytes (elfClass arch)).val = w from rfl,
    space, quotient, Nat.le_add_right, aligned, List.length_map, endPos, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left, Prod.mk.injEq] at eq
  exact ⟨eq.1, count, eq.2, read eq.1⟩

#print axioms pairSection
end Relr.Extracted
