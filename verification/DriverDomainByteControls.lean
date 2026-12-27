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

/-- Build only the requested slice when decoding section data. -/
theorem imageExtract (n w i j : Nat) : (image n w).extract i j =
    ⟨((List.range (min (j-i) (n-i))).map fun k => Literal.digit w (i+k)).toArray⟩ := by
  rw [image,(saved n w).property]
  apply Literal.file_extract
  rw [← List.map_drop,List.range_eq_range',List.drop_range',Nat.zero_add,Nat.mul_one,
    List.range'_eq_map_range,← List.map_take,← List.map_take,List.take_range,List.map_map]
  rfl

/-- Read an in-bounds little-endian field in one shift. For a field crossing
the end, retain the reader's zero padding, even if w has more digits. -/
theorem imageNumber (n w p k : Nat) : number (image n w) p k =
    if p + k ≤ n then (w >>> (8*p)) % 256^k
    else Relr.value (Relr.Store.read (bytes (image n w)) p k) := by
  split
  · rename_i bound
    induction k generalizing p with
    | zero => simp [number,Relr.Store.read,Relr.value,Nat.mod_one]
    | succ k ih =>
      have next : number (image n w) p (k+1) =
          bytes (image n w) p + 256 * number (image n w) (p+1) k := by
        simp only [number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,
          List.map_map,Relr.value,Nat.add_zero,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
      rw [next,imageByte,ite_eq_left (by omega),ih (p+1) (by omega),Nat.mul_add,
        Nat.mul_one,Nat.shiftRight_add,Nat.pow_succ',Nat.mod_mul,
        Nat.shiftRight_eq_div_pow _ 8]
  · rfl

section
attribute [local cbv_opaque] image
attribute [local cbv_eval] imageByte imageNumber

-- The high byte of the candidate lies outside the two-byte file.
example : number (image 2 0xabcdef) 0 2 = 0xcdef ∧
    number (image 2 0xabcdef) 1 4 = 0xcd ∧
    number (image 2 0xabcdef) 3 1 = 0 := by decide_cbv

example : ((image 2 0xabcdef).extract 1 4).data = #[0xcd] ∧
    ((image 2 0xabcdef).extract 2 4).data = #[] ∧
    ((image 2 0xabcdef).extract 1 0).data = #[] := by
  simp only [imageExtract]
  decide +kernel
end

/-- Check both directions together so the kernel only builds the fixture once.
The packed number is just a candidate until both equalities are proved. -/
abbrev Packed (b : ByteArray) (n w : Nat) := (packBytes b,b) = (w,Literal.file n w)

theorem Packed.pack {b n w} (h : Packed b n w) : packBytes b = w := congrArg Prod.fst h

theorem Packed.eq {b n w} (h : Packed b n w) : b = image n w :=
  checkedImage n w (congrArg Prod.snd h)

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
