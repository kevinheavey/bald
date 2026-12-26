import SparseNumber

/-! Read a closed ELF fixture as a little-endian number. Each use of
`checkedImage` verifies the entire byte array against the literal in the kernel.
Keeping that array opaque avoids reducing it again for every field. -/
namespace DriverDomainByteControls
open Relr.Elf

def packBytes (b : ByteArray) : Nat :=
  b.data.toList.foldr (fun x n => x.toNat + 256*n) 0

private opaque saved (n w : Nat) : {b : ByteArray // b = Literal.file n w} := ⟨_,rfl⟩
def image (n w : Nat) := (saved n w).val

theorem checkedImage {b : ByteArray} (n w : Nat) (eq : b = Literal.file n w) :
    b = image n w :=
  eq.trans (saved n w).property.symm

theorem imageSize (n w : Nat) : (image n w).size = n := by
  rw [image,(saved n w).property,Literal.file_size]

theorem imageByte (n w p : Nat) : bytes (image n w) p =
    if p < n then w >>> (8*p) % 256 else 0 := by
  unfold bytes
  simp only [imageSize]
  split
  · simp only [image,(saved n w).property,Literal.file,ByteArray.get,List.getElem_toArray,
      List.getElem_map,List.getElem_range,Literal.digit]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  · rfl

theorem setByte (b : ByteArray) (i j : Nat) (v : UInt8) :
    bytes (b.set! i v) j = if i = j ∧ j < b.size then v.toNat else bytes b j := by
  unfold bytes
  simp only [ByteArray.size_set!]
  by_cases h : j < b.size
  · simp only [h,dite_true,and_true]
    split
    · subst i
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_self b j v h)
    · rename_i ne
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_ne b i j v ne h)
  · simp [h]

end DriverDomainByteControls
