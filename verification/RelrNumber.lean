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

def fieldValue (b : ByteArray) (p n : Nat) := accumulate b p n 0

@[csimp] theorem number_direct : number = fieldValue := by
  funext b p n
  simp [fieldValue,accumulated]

end Relr.Elf
