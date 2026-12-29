import WasmLinkValidSpec

/-! A string of Rust is valid UTF-8, so a name that comes from one passes the test of WebAssembly's validator (`utf8`). -/
namespace WasmLink
open CoreLink

/-- The test goes on after a whole character. -/
theorem utf8_char (c : Char) (rest : List Nat) : utf8 ((String.utf8EncodeChar c).map UInt8.toNat++rest) = utf8 rest := by
  have valid : c.val.toNat < 0xd800 ∨ (0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid
  have byte : ∀ n, n < 256 → (UInt8.ofNat n).toNat = n := fun n h => by simp; omega
  unfold String.utf8EncodeChar
  generalize c.val.toNat = v at valid
  dsimp only
  split
  · rw [List.map_singleton, List.singleton_append, byte _ (by omega), utf8.eq_def]
    dsimp only
    rw [ite_eq_left (by omega)]
  · split
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [byte _ (by omega), byte _ (by omega), utf8.eq_def]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      have : utf8.tail (v%64+128) = true := by simp only [utf8.tail, Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [this, Bool.true_and]
    · split
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [byte _ (by omega), byte _ (by omega), byte _ (by omega), utf8.eq_def]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
          ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        have t1 : utf8.tail (v%64+128) = true := by simp only [utf8.tail, Bool.and_eq_true, decide_eq_true_eq]; omega
        have t2 : utf8.tail (v/64%64+128) = true := by simp only [utf8.tail, Bool.and_eq_true, decide_eq_true_eq]; omega
        have t3 : (v/4096%16+224 != 0xe0 || decide (0xa0 ≤ v/64%64+128)) = true := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]; omega
        have t4 : (v/4096%16+224 != 0xed || decide (v/64%64+128 < 0xa0)) = true := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]; omega
        rw [t1, t2, t3, t4]
        simp only [Bool.true_and]
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [byte _ (by omega), byte _ (by omega), byte _ (by omega), byte _ (by omega), utf8.eq_def]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        have t0 : (decide (0xf0 ≤ v/262144%8+240) && decide (v/262144%8+240 < 0xf5)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have t1 : utf8.tail (v%64+128) = true := by simp only [utf8.tail, Bool.and_eq_true, decide_eq_true_eq]; omega
        have t2 : utf8.tail (v/64%64+128) = true := by simp only [utf8.tail, Bool.and_eq_true, decide_eq_true_eq]; omega
        have t3 : utf8.tail (v/4096%64+128) = true := by simp only [utf8.tail, Bool.and_eq_true, decide_eq_true_eq]; omega
        have t4 : (v/262144%8+240 != 0xf0 || decide (0x90 ≤ v/4096%64+128)) = true := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]; omega
        have t5 : (v/262144%8+240 != 0xf4 || decide (v/4096%64+128 < 0x90)) = true := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]; omega
        rw [t0, t1, t2, t3, t4, t5]
        simp only [Bool.true_and, Bool.and_true]

/-- **The bytes of a valid string pass the test.** -/
theorem utf8_valid {b : ByteArray} (h : b.IsValidUTF8) : utf8 (letters (spell b)) = true := by
  obtain ⟨cs, rfl⟩ := h
  rw [spell, letters_exact (fun c m => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp m; exact x.toNat_lt)]
  have bytes : (cs.utf8Encode).data.toList = cs.flatMap String.utf8EncodeChar := by
    simp only [List.utf8Encode, List.toList_data_toByteArray]
  rw [bytes]
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, List.map_append, utf8_char, ih (by simp only [List.utf8Encode, List.toList_data_toByteArray])]

#print axioms utf8_valid

end WasmLink
