import WasmLinkTablesCodec

/-! Padded LEB128 numbers. Compilers leave room for a relocation by spelling
a number with more bytes than it needs. `getUnsigned_iff` says exactly
which spellings are read, and as what. -/
namespace WasmLink
open CoreLink Tables

/-- The `k`-byte spelling of a number. The shortest one is the usual
encoding and longer ones are padded. -/
def padded : Nat → Nat → List UInt8
  | 0, _ => []
  | 1, v => [UInt8.ofNat v]
  | k+2, v => UInt8.ofNat (v%128+128) :: padded (k+1) (v/128)

/-- These bytes stand at position `p`. -/
def Spelled (b : ByteArray) (p : Nat) : List UInt8 → Prop
  | [] => True
  | c :: cs => (∃ h : p < b.size, b[p] = c) ∧ Spelled b (p+1) cs

theorem padded_length (k v : Nat) : (padded k v).length = k := by
  fun_induction padded <;> simp_all

private theorem ite_at {t : Prop} [Decidable t] (f g : Get α) (b : ByteArray) (p : Nat) :
    (if t then f else g : Get α) b p = if t then f b p else g b p := by
  split <;> rfl

private theorem dite_at {t : Prop} [Decidable t] (f : t → Get α) (g : ¬t → Get α) (b : ByteArray) (p : Nat) :
    (if h : t then f h else g h : Get α) b p = if h : t then f h b p else g h b p := by
  split <;> rfl

private theorem getUnsigned_step (bits : Nat) (b : ByteArray) (p : Nat) :
    getUnsigned bits b p =
      if h : p < b.size then
        let c := b[p].toNat
        if c < 128 then
          if c < 2^bits then .ok (c, p+1) else .error s!"number too large at {p+1}"
        else if bits ≤ 7 then .error s!"number too long at {p+1}"
        else match getUnsigned (bits-7) b (p+1) with
          | .ok (v, q) => .ok (c-128+128*v, q)
          | .error e => .error e
      else .error s!"truncated at {p}" := by
  rw [getUnsigned]
  simp only [Bind.bind, Get.byte]
  by_cases h : p < b.size
  · simp only [h, dite_true]
    refine (ite_at _ _ _ _).trans ?_
    split
    · by_cases fits : b[p].toNat < 2^bits <;> simp [fits, Pure.pure, Get.check, Get.fail] <;> rfl
    · refine (dite_at _ _ _ _).trans ?_
      split
      · rfl
      · simp only [Pure.pure]
        cases getUnsigned (bits-7) b (p+1) <;> rfl
  · simp [h]

/-- An unsigned number is read from exactly the spellings of at most
`bits/7` bytes, rounded up. -/
theorem getUnsigned_iff (bits : Nat) (pos : 0 < bits) (b : ByteArray) (p v q : Nat) :
    getUnsigned bits b p = .ok (v, q) ↔
      v < 2^bits ∧ ∃ k, 0 < k ∧ k ≤ (bits+6)/7 ∧ q = p+k ∧ v < 128^k ∧ Spelled b p (padded k v) := by
  induction bits using Nat.strongRecOn generalizing p v q with
  | ind bits ih =>
    rw [getUnsigned_step]
    constructor
    · intro h
      split at h
      · rename_i inside
        dsimp only at h
        split at h
        · rename_i small
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨‹_›, 1, by omega, by omega, rfl, by simpa using small, by simp [padded, Spelled, inside]⟩
          · simp at h
        · rename_i large
          split at h
          · simp at h
          · rename_i long
            split at h
            · rename_i w r rest
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨fits, k, pos', le, rfl, bound, spelled⟩ := (ih _ (by omega) (by omega) _ _ _).1 rest
              have byteBound : b[p].toNat < 256 := b[p].toNat_lt
              have power : 2^bits = 128*2^(bits-7) := by
                rw [show (128 : Nat) = 2^7 from rfl, ← Nat.pow_add]; congr 1; omega
              obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
              refine ⟨by omega, k+2, by omega, by omega, by omega, by rw [Nat.pow_succ]; omega, ?_⟩
              rw [padded, show (b[p].toNat-128+128*w)%128+128 = b[p].toNat by omega,
                show (b[p].toNat-128+128*w)/128 = w by omega]
              exact ⟨⟨inside, by simp⟩, spelled⟩
            · simp at h
      · simp at h
    · rintro ⟨fits, k, pos', le, rfl, bound, spelled⟩
      match k, pos' with
      | 1, _ =>
        obtain ⟨⟨inside, same⟩, _⟩ := spelled
        have small : v < 128 := by simpa using bound
        have value : b[p].toNat = v := by rw [same]; simp; omega
        simp [inside, value, small, fits]
      | k+2, _ =>
        rw [padded] at spelled
        obtain ⟨⟨inside, same⟩, rest⟩ := spelled
        have value : b[p].toNat = v%128+128 := by rw [same]; simp; omega
        have power : 2^bits = 128*2^(bits-7) := by
          rw [show (128 : Nat) = 2^7 from rfl, ← Nat.pow_add]; congr 1; omega
        have tail := (ih (bits-7) (by omega) (by omega) (p+1) (v/128) (p+1+(k+1))).2
          ⟨by omega, k+1, by omega, by omega, rfl, by rw [Nat.pow_succ] at bound; omega, rest⟩
        simp only [inside, dite_true, value, tail, show ¬ v%128+128 < 128 by omega,
          show ¬ bits ≤ 7 by omega, ite_false, Except.ok.injEq, Prod.mk.injEq]
        omega

end WasmLink
