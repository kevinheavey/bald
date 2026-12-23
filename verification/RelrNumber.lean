import RelrElf

/-! A bytewise ELF field read equivalent to decoding the list of bytes.
Large object directories can require millions of these reads. -/
namespace Relr.Elf

private def accumulate (b : ByteArray) (p : Nat) : Nat → Nat → Nat
  | 0, v => v
  | i+1, v => accumulate b p i (bytes b (p+i) + 256*v)

private theorem lastByte (xs : List Nat) (x : Nat) :
    value (xs ++ [x]) = value xs + 256^xs.length*x := by
  induction xs with
  | nil => simp [value]
  | cons y ys ih =>
    simp only [List.cons_append,List.length_cons,value,ih,Nat.pow_succ',Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc]

private theorem accumulated (b : ByteArray) (p n v : Nat) :
    accumulate b p n v = number b p n + 256^n*v := by
  induction n generalizing v with
  | zero => simp [accumulate,number,Store.read,value]
  | succ n ih =>
    rw [accumulate,ih]
    simp [number,Store.read,List.range_succ,lastByte,Nat.pow_succ,Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc]

/-- Four bytes inside the file, in one machine word. -/
@[inline] private def half (b : ByteArray) (p : Nat) (h : p+4 ≤ b.size) : UInt64 :=
  (b[p]'(by omega)).toUInt64 + 256*((b[p+1]'(by omega)).toUInt64 +
    256*((b[p+2]'(by omega)).toUInt64 + 256*(b[p+3]'(by omega)).toUInt64))

private theorem half_value (b : ByteArray) (p : Nat) (h : p+4 ≤ b.size) :
    (half b p h).toNat = accumulate b p 4 0 ∧ (half b p h).toNat < 2^32 := by
  have h0 := (b[p]'(by omega)).toNat_lt
  have h1 := (b[p+1]'(by omega)).toNat_lt
  have h2 := (b[p+2]'(by omega)).toNat_lt
  have h3 := (b[p+3]'(by omega)).toNat_lt
  have in0 : p < b.size := by omega
  have in1 : p+1 < b.size := by omega
  have in2 : p+2 < b.size := by omega
  have in3 : p+3 < b.size := by omega
  have get (i : Nat) (h : i < b.size) : b.get i h = b[i] := rfl
  simp only [half,accumulate,bytes,Nat.add_zero,in0,in1,in2,in3,dite_true,UInt64.toNat_add,UInt64.toNat_mul,
    UInt8.toNat_toUInt64,UInt64.reduceToNat,get]
  omega

/-- The sizes of most fields need no arithmetic on natural numbers. -/
def fieldValue (b : ByteArray) (p n : Nat) : Nat :=
  if h : n = 8 ∧ p+8 ≤ b.size then
    (half b p (by omega) + 4294967296*half b (p+4) (by omega)).toNat
  else if h : n = 4 ∧ p+4 ≤ b.size then (half b p h.2).toNat
  else accumulate b p n 0

@[csimp] theorem number_direct : number = fieldValue := by
  funext b p n
  have whole : number b p n = accumulate b p n 0 := by simp [accumulated]
  rw [whole,fieldValue]
  split
  · rename_i h
    obtain ⟨rfl,room⟩ := h
    have low := half_value b p (by omega)
    have high := half_value b (p+4) (by omega)
    have join : accumulate b p 8 0 = accumulate b p 4 0 + 2^32*accumulate b (p+4) 4 0 := by
      simp only [accumulate,Nat.add_assoc,Nat.reduceAdd]
      omega
    rw [UInt64.toNat_add,UInt64.toNat_mul,join,← low.1,← high.1]
    simp only [UInt64.reduceToNat]
    omega
  · split
    · rename_i h
      obtain ⟨rfl,room⟩ := h
      exact (half_value b p room).1.symm
    · rfl

end Relr.Elf
