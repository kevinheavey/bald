import CliTrieLookup

/-! Corollaries for the parser. A complete spelling preempts a shorter
joined prefix in every vocabulary that declares it. A match in a different
vocabulary cannot supply that override. -/
open Aeneas Aeneas.Std Result
open core.str.iter core.iter.traits.iterator IteratorStream
namespace CliTrie

theorem exactWins (ns : List Node) (coff long : Bool) (i : Nat) (n : Node) (depth : Nat)
    (bs : List Std.U8) {count : Std.Usize} {mask : Std.U8} (k : Nat)
    (found : fullName ns coff i n bs = some (count,mask)) (declared : bit mask k = true) :
    best ns coff long k i n depth bs = some false := by
  induction bs generalizing i n depth with
  | nil =>
    simp only [fullName, accept] at found
    split at found
    · contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
    simp [best, claim, declared]
  | cons b bs ih =>
    cases path : edge ns coff i n b with
    | none => simp [fullName, path] at found
    | some pair =>
      obtain ⟨j,c⟩ := pair
      simp [fullName, path] at found
      simp [best, path, ih j c (depth + 1) found, prefer]

theorem anyBit (mask : Std.U8) : decide (mask.val ≠ 0) = (List.range 8).any (bit mask) := by
  apply Bool.eq_iff_iff.mpr
  simp
  constructor
  · intro h
    by_contra! z
    apply h
    have zero : mask.bv = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k lt
      simpa [bit] using z k lt
    change mask.bv.toNat = 0
    simp [zero]
  · rintro ⟨k, _, hk⟩ eq
    have z : mask = 0#u8 := UScalar.eq_of_val_eq eq
    simp [z, bit] at hk

theorem readBytes (xs : List Std.U8) : Reads IteratorBytes.next (Bytes.mk xs) xs := by
  induction xs with
  | nil => exact .nil (j := ⟨[]⟩) rfl
  | cons b bs ih => exact .cons rfl ih

theorem prepend (xs : List Std.U8) :
    Reads (IteratorChain (IteratorOnce Std.U8) IteratorBytes).next
      ⟨some ⟨some 45#u8⟩,⟨xs⟩⟩ (45#u8 :: xs) :=
  chain (IteratorOnce Std.U8) IteratorBytes (once 45#u8) (readBytes xs)

/-- `-ab` in the table of `recognize_example`. -/
theorem wins_example : best example_nodes false false 0 0 example_root 0 [45#u8,97#u8,98#u8] = some false := by
  have found : (fullName example_nodes false 0 example_root [45#u8,97#u8,98#u8]).map Prod.snd = some 1#u8 := by decide +kernel
  obtain ⟨⟨count,mask⟩,is,rfl⟩ := Option.map_eq_some_iff.mp found
  exact exactWins example_nodes false false 0 example_root 0 _ 0 is (by decide +kernel)

#print axioms exactWins
#print axioms wins_example
end CliTrie
