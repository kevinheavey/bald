import MachoReadBytes

/-! Names that end at the first NUL. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
namespace MachoInput

/-- The bytes before the first NUL. -/
def upto (l : List Std.U8) : List Std.U8 := l.takeWhile (· ≠ 0#u8)

theorem upto_cons (b : Std.U8) (l : List Std.U8) : upto (b :: l) = if b = 0#u8 then [] else b :: upto l := by
  unfold upto
  rw [List.takeWhile_cons]
  by_cases h : b = 0#u8
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h,ite_eq_left (by simpa using h)]

theorem byte_at (l : List Std.U8) (p : Nat) (h : p < l.length) : (bytes l).get! p = raw l[p] := by
  show (bytes l).data[p]! = _
  have size : p < (bytes l).data.size := by simpa using (show p < (bytes l).size by simpa using h)
  rw [getElem!_pos (bytes l).data p size]
  simp [bytes]

theorem raw_zero (b : Std.U8) : (raw b == 0) = decide (b = 0#u8) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [raw] using congrArg UInt8.toNat h
  · rintro rfl; rfl

/-- The Lean linker stops at the same byte. -/
theorem zero_found (l : List Std.U8) : ∀ (n p : Nat), p + n ≤ l.length → CoreLink.findZero (bytes l) p (p+n) = p + (upto (field l p n)).length := by
  intro n
  induction n with
  | zero => intro p _; rw [CoreLink.findZero]; simp [upto,field]
  | succ n ih =>
    intro p fits
    have cut : field l p (n+1) = l[p] :: field l (p+1) n := by
      simp only [field]
      rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons]
    rw [CoreLink.findZero,ite_eq_left (by omega),byte_at l p (by omega),raw_zero,cut]
    rw [upto_cons]
    by_cases zero : l[p] = 0#u8
    · simp only [zero,decide_true,ite_true,List.length_nil,Nat.add_zero]
    · have := ih (p+1) (by omega)
      rw [show p+1+n = p+(n+1) by omega] at this
      simp only [zero,decide_false,Bool.false_eq_true,ite_false,this,List.length_cons]
      omega

theorem upto_prefix (l : List Std.U8) : l.take (upto l).length = upto l :=
  List.prefix_iff_eq_take.mp (List.takeWhile_prefix _) |>.symm

theorem cut_name (l : List Std.U8) (p n : Nat) (fits : p + n ≤ l.length) :
    (bytes l).extract p (CoreLink.findZero (bytes l) p (p+n)) = bytes (upto (field l p n)) := by
  rw [zero_found l n p fits,LinkFields.bytes_extract]
  have short : (upto (field l p n)).length ≤ n := by
    have := (List.takeWhile_prefix (l := field l p n) (· ≠ 0#u8)).length_le
    rw [field_length fits] at this
    exact this
  have : ∀ k, k ≤ n → field l p k = (field l p n).take k := by
    intro k le
    simp only [field,List.take_take,Nat.min_eq_left le]
  rw [this _ short,upto_prefix]

/-- A name in a field of 16 bytes. -/
def named (l : List Std.U8) : String := CoreLink.spell (bytes (upto l))

theorem upto_length (l : List Std.U8) : (upto l).length = l.findIdx (fun x => decide (x = 0#u8)) := by
  unfold upto
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.takeWhile_cons,List.findIdx_cons]
    by_cases h : b = 0#u8 <;> simp [h]
    simpa using ih

theorem owned_ok {s : Str} {t : String} (valid : (Str.utf8 s).validateUTF8 = true) (h : Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t) : CoreLink.named t = CoreLink.spell (bytes (Slice.val s)) := by
  have spec := Str.Insts.AllocBorrowToOwnedString.to_owned.spec s (ByteArray.validateUTF8_eq_true_iff.mp valid)
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  unfold CoreLink.named
  rw [show t.toUTF8 = _ from spec]
  congr 1
  apply ByteArray.ext
  unfold Str.utf8 bytes raw
  simp only [List.data_toByteArray]
  congr 1
  apply List.map_congr_left
  intro b _
  apply UInt8.toNat_inj.mp
  show b.val % 256 = b.bv.toNat
  exact Nat.mod_eq_of_lt b.bv.isLt

end MachoInput
