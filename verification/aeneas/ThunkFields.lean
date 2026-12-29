import DelayArm64
import PeLinkJumps
import Mathlib.Tactic.IntervalCases

/-! The fields of the code that Bald makes for imports, read as the claim about PE links does. -/
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Field extend)
open DelayStore (Fills filled near)
open DelayArm64 (page offset branch adrp add)
namespace ThunkFields

/-- The rule of IMAGE_REL_ARM64_PAGEOFFSET_12L. -/
def access : Rule := ⟨.pageOffset,.access⟩

/-- `ldr xN, [xN]` -/
def load (register : Nat) : Nat := 0xf9400000+register*33

theorem signed {a : Nat} (small : a < 2^63) : Int.bmod (a : Int) (2^64) = a := by
  simp only [Int.bmod_def]
  split_ifs <;> omega

/-- What a linker writes has the value that it was written for, and the rest of the instruction. -/
theorem written {r : Rule} {place target word : Nat} {v : Int} (fills : Fills r place target word)
    (value : r.value ⟨0,place⟩ {rva := Int.bmod target (2^64)} 0 word = .ok v) :
    r.field.reads (filled r place target word) v ∧ r.field.rest (filled r place target word) = r.field.rest word := by
  unfold Fills Rule.apply at fills
  rw [value] at fills
  simp only [bind,Except.bind] at fills
  split at fills
  · rename_i out run
    cases fills
    exact Field.write_exact run
  · simp [Rule.constant,Option.elim] at fills

/-- A field that counts from its end. -/
theorem near_ok {place target : Nat} (fills : Fills near place target 0) (small : target < 2^63) :
    filled near place target 0 < 2^32 ∧ extend 32 (filled near place target 0) = (target : Int)-(place+4) := by
  obtain ⟨⟨low_,back⟩,_⟩ := written (v := (target : Int)-(place+4)) fills (by
    simp only [Rule.value,near,PeLink.Reloc.Formula.compute,PeLink.Reloc.Field.read,signed small]
    exact congrArg Except.ok (by rw [show PeLink.Reloc.extend (8*4) 0 = 0 by decide]; push_cast; omega))
  refine ⟨?_,back rfl⟩
  rw [low_]
  unfold PeLink.Reloc.low
  omega

/-! ## Instructions of ARM64 -/

/-- An instruction whose bits outside a mask are free. -/
private theorem masked {u m c : Nat} (small : u < 2^32) (low_ : c < 2^32) (each : ∀ i < 32, m.testBit i = true → (u/2^i%2 = 1 ↔ c/2^i%2 = 1))
    (inside : ∀ i < 32, m.testBit i = false → c.testBit i = false) : u &&& m = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases lt : i < 32
  · cases at_ : m.testBit i with
    | true =>
      rw [Bool.and_true,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_decide.mpr (each i lt at_)
    | false => simp [inside i lt at_]
  · have big : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega : u < 2^i),Nat.testBit_lt_two_pow (by omega : c < 2^i)]
    simp

/-- The registers that Bald's code uses. -/
def Used (r : Nat) : Prop := r = 0 ∨ r = 2 ∨ r = 16 ∨ r = 17

/-- `adrp` keeps its register, whatever the number of the page. -/
theorem adrp_word {r u : Nat} (used : Used r) (rest : Field.rest .adr u = Field.rest .adr (adrp r)) : u < 2^32 ∧ u &&& 0x9f00001f = adrp r := by
  obtain ⟨b,c,sb,sc,rfl⟩ : ∃ b c, b < 2^19 ∧ c < 4 ∧ u = adrp r+b*32+c*536870912 := by
    refine ⟨u/32%524288,u/536870912%4,by omega,by omega,?_⟩
    have : r < 32 := by rcases used with h | h | h | h <;> omega
    simp only [Field.rest,PeLink.Reloc.bits,adrp,Nat.reducePow] at rest ⊢
    omega
  clear rest
  unfold adrp
  rcases used with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd,Nat.add_zero] <;>
    refine ⟨by omega,masked (by omega) (by decide) (fun i lt at_ => ?_) (by decide)⟩ <;>
    interval_cases i <;> first | (exact absurd at_ (by decide)) | (simp only [Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,iff_true]; omega)

/-- `add` and `ldr` keep theirs, whatever the rest of the address. -/
theorem offset_word {c u : Nat} (used : c = add 0 ∨ c = add 2 ∨ c = add 17 ∨ c = load 16) (rest : u - PeLink.Reloc.bits u 10 12*2^10 = c - PeLink.Reloc.bits c 10 12*2^10) :
    u < 2^32 ∧ u &&& 0xffc003ff = c := by
  obtain ⟨b,sb,rfl⟩ : ∃ b, b < 4096 ∧ u = c+b*1024 := by
    refine ⟨u/1024%4096,by omega,?_⟩
    simp only [PeLink.Reloc.bits,Nat.reducePow] at rest
    rcases used with rfl | rfl | rfl | rfl <;> simp only [add,load,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] at rest ⊢ <;> omega
  clear rest
  rcases used with rfl | rfl | rfl | rfl <;> simp only [add,load,Nat.reduceMul,Nat.reduceAdd,Nat.zero_mul,Nat.add_zero] <;>
    refine ⟨by omega,masked (by omega) (by decide) (fun i lt at_ => ?_) (by decide)⟩ <;>
    interval_cases i <;> first | (exact absurd at_ (by decide)) | (simp only [Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,iff_true]; omega)

/-- So does `b`. -/
theorem branch_word {u : Nat} (rest : Field.rest .branch26 u = Field.rest .branch26 0x14000000) : u < 2^32 ∧ u &&& 0xfc000000 = 0x14000000 := by
  obtain ⟨b,sb,rfl⟩ : ∃ b, b < 67108864 ∧ u = 335544320+b := by
    refine ⟨u%67108864,by omega,?_⟩
    simp only [Field.rest,PeLink.Reloc.bits,Nat.reducePow,Nat.reduceMod,Nat.reduceSub,Nat.div_one] at rest
    omega
  refine ⟨by omega,masked (by omega) (by decide) (fun i lt at_ => ?_) (by decide)⟩
  interval_cases i <;> first | (exact absurd at_ (by decide)) | (simp only [Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,iff_true]; omega)

/-- The page of an address, in `adrp`. -/
theorem page_ok {r place target : Nat} (used : Used r) (fills : Fills page place target (adrp r)) (small : target < 2^63) :
    filled page place target (adrp r) < 2^32 ∧ filled page place target (adrp r) &&& 0x9f00001f = adrp r ∧
      Field.read .adr (filled page place target (adrp r)) = ((target/4096 : Nat) : Int)-((place/4096 : Nat) : Int) := by
  obtain ⟨back,rest⟩ := written (v := ((target/4096 : Nat) : Int)-((place/4096 : Nat) : Int)) fills (by
    simp only [Rule.value,page,PeLink.Reloc.Formula.compute,signed small,
      show PeLink.Reloc.Field.read .adr (adrp r) = 0 by rcases used with rfl | rfl | rfl | rfl <;> decide]
    exact congrArg Except.ok (by push_cast; omega))
  obtain ⟨one,two⟩ := adrp_word used rest
  exact ⟨one,two,back⟩

/-- The rest of an address, in `add`. -/
theorem offset_ok {r place target : Nat} (used : r = 0 ∨ r = 2 ∨ r = 17) (fills : Fills offset place target (add r)) (small : target < 2^63) :
    filled offset place target (add r) < 2^32 ∧ filled offset place target (add r) &&& 0xffc003ff = add r ∧
      Field.read .add (filled offset place target (add r)) = ((target%4096 : Nat) : Int) := by
  obtain ⟨back,rest⟩ := written (v := ((target%4096 : Nat) : Int)) fills (by
    simp only [Rule.value,offset,PeLink.Reloc.Formula.compute,signed small,
      show PeLink.Reloc.Field.read .add (add r) = 0 by rcases used with rfl | rfl | rfl <;> decide]
    exact congrArg Except.ok (by push_cast; omega))
  obtain ⟨one,two⟩ := offset_word (by rcases used with rfl | rfl | rfl <;> simp) rest
  exact ⟨one,two,back⟩

/-- The same in `ldr`. -/
theorem access_ok {place target : Nat} (fills : Fills access place target (load 16)) (small : target < 2^63) :
    filled access place target (load 16) < 2^32 ∧ filled access place target (load 16) &&& 0xffc003ff = load 16 ∧
      Field.read .access (filled access place target (load 16)) = ((target%4096 : Nat) : Int) := by
  obtain ⟨back,rest⟩ := written (v := ((target%4096 : Nat) : Int)) fills (by
    simp only [Rule.value,access,PeLink.Reloc.Formula.compute,signed small,show PeLink.Reloc.Field.read .access (load 16) = 0 by decide]
    exact congrArg Except.ok (by push_cast; omega))
  obtain ⟨one,two⟩ := offset_word (by simp) rest
  exact ⟨one,two,back⟩

/-- The distance of a branch. -/
theorem branch_ok {place target : Nat} (fills : Fills branch place target 0x14000000) (small : target < 2^63) :
    filled branch place target 0x14000000 < 2^32 ∧ filled branch place target 0x14000000 &&& 0xfc000000 = 0x14000000 ∧
      Field.read .branch26 (filled branch place target 0x14000000) = (target : Int)-place := by
  obtain ⟨back,rest⟩ := written (v := (target : Int)-place) fills (by
    simp only [Rule.value,branch,PeLink.Reloc.Formula.compute,signed small,show PeLink.Reloc.Field.read .branch26 0x14000000 = 0 by decide]
    exact congrArg Except.ok (by push_cast; omega))
  obtain ⟨one,two⟩ := branch_word rest
  exact ⟨one,two,back⟩

#print axioms near_ok
#print axioms page_ok
#print axioms offset_ok
#print axioms access_ok
#print axioms branch_ok
end ThunkFields
