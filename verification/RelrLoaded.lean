import RelrCodec

/-! The packed table as loaders read it. `readIncremental` is what Bald reads before it changes a file. -/
namespace Relr

/-- What a loader reads. GNU ld, LLD and Bald fill up a table that got smaller with the word 1, a bitmap without a bit, and loaders do nothing for it. So a table
can also start with such words, if no address is left. A bitmap with a bit there has no place: loaders write to a wild address. The rest is as in `readIncremental`. -/
def readLoaded (data : List Nat) : Option (List Nat) :=
  if data.length % 8 = 0 then checked none ((readWords 8 false (data.length / 8) data).dropWhile (· == 1))
  else none

/-- Both agree on a table that starts with an address. -/
theorem readLoaded_of {data sites : List Nat} (h : readIncremental data = some sites) : readLoaded data = some sites := by
  unfold readIncremental at h
  unfold readLoaded
  split at h
  · rename_i whole
    rw [ite_eq_left whole]
    cases words : readWords 8 false (data.length / 8) data with
    | nil => rwa [words] at h
    | cons x xs =>
      by_cases one : x = 1
      · subst one
        rw [words] at h
        simp [checked] at h
      · rw [List.dropWhile_cons_of_neg (by simpa using one), ← words]
        exact h
  · cases h

/-- A table of only such words names no address. -/
theorem readLoaded_padding (n : Nat) : readLoaded (serialize 8 false (List.replicate n 1)) = some [] := by
  have length : (serialize 8 false (List.replicate n 1)).length = 8 * n := by rw [byteSize, List.length_replicate]
  have words := readSerialized 8 false (List.replicate n 1) (fun x mem => by rw [(List.mem_replicate.mp mem).2]; decide)
  rw [List.length_replicate] at words
  have none_ : ∀ n, (List.replicate n 1).dropWhile (· == 1) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rwa [List.replicate_succ, List.dropWhile_cons_of_pos (by decide)]
  unfold readLoaded
  rw [ite_eq_left (by omega), length, Nat.mul_div_cancel_left _ (by decide), words, none_]
  rfl

/-- A bitmap with a bit before the first address is refused, also behind such words. -/
example : readLoaded (serialize 8 false [1,3]) = none ∧ readLoaded (serialize 8 false [3]) = none ∧ readLoaded (serialize 8 false [1,0x1000,3]) = some [0x1000,0x1008] := by decide

#print axioms readLoaded_of
#print axioms readLoaded_padding
end Relr
