import RelrEncode
import RelrAuth

/-! ELF1 and ELF2. Both Rust encoders satisfy the same independent loader.
The stream starts with the smallest site, contains no empty bitmaps,
and never needs more words than there are distinct sites. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open History

def LoaderContract (w : Nat) (sites words : List Nat) : Prop :=
  Relr.decode w words = canonical sites ∧
  words.head? = (canonical sites).head? ∧
  1 ∉ words ∧ (∀ word ∈ words, word < 256 ^ w) ∧
  words.length ≤ (canonical sites).length ∧ (canonical sites).length ≤ sites.length

private theorem codec (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (even : ∀ x ∈ xs, x % 2 = 0) (fits : ∀ x ∈ xs, x < 256 ^ w) :
    LoaderContract w xs (Relr.encode w (canonical xs)) := by
  have sorted := canonical_sorted xs
  have unique : (canonical xs).Nodup := sorted.imp (fun a => Nat.ne_of_lt a)
  have subset : canonical xs ⊆ xs := fun {x} hx => (canonical_mem x xs).mp hx
  have parity : ∀ x ∈ canonical xs, x % 2 = 0 := fun x hx => even x (subset hx)
  obtain ⟨cap, width⟩ := packBounds w hw (canonical xs).length none (canonical xs)
    (fun x hx => fits x (subset hx))
  refine ⟨?_, ?_, noEmptyBitmap w _ parity, width, cap, unique.length_le_of_subset subset⟩
  · simpa using roundTrip w hw (canonical xs) sorted parity 0
  · cases canonical xs <;> rfl

theorem ordinaryLoader (size : WordSize) (s : Slice Std.U64)
    (even : ∀ x ∈ s.val, x.val % 2 = 0)
    (fits : ∀ x ∈ s.val, x.val < 256 ^ (wordBytes size).val) :
    bald_elf_relr.encode s size ⦃ words _ =>
      LoaderContract (wordBytes size).val (s.val.map UScalar.val) (words.val.map UScalar.val) ⦄ := by
  apply WP.spec_mono (encodeSites size s even)
  rintro ⟨words, sorted⟩ ⟨_, _, eq⟩
  simp only [WP.uncurry', eq]
  apply codec _ (by cases size <;> decide)
  · exact List.forall_mem_map.mpr even
  · exact List.forall_mem_map.mpr fits

theorem authLoader (s : Slice Std.U64) (even : ∀ x ∈ s.val, x.val % 2 = 0) :
    encode_auth s ⦃ words _ =>
      LoaderContract 8 (s.val.map UScalar.val) (words.val.map UScalar.val) ⦄ := by
  apply WP.spec_mono (Auth.encodeSites s even)
  rintro ⟨words, sorted⟩ ⟨_, _, eq⟩
  simp only [WP.uncurry', eq]
  apply codec _ (.inr rfl)
  · exact List.forall_mem_map.mpr even
  · exact List.forall_mem_map.mpr (fun x _ => UScalar.hmax x)

#print axioms ordinaryLoader
#print axioms authLoader
end Relr.Extracted
