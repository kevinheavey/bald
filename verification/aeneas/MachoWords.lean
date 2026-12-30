import MachoBytes
import MachoLinkRelocField
import MachoLinkTablesStubs

/-! What the reference linker writes for one arm64 instruction, as a bit
vector. The proofs about stubs and thunks compare their words with these. -/
open Aeneas Aeneas.Std Result
open MachoLink.Reloc (Form insert pageOf fits)
namespace MachoWords

private theorem even {b : Bool} (h : b = true) (m : String) : CoreLink.require b m = .ok () := by
  subst h; rfl

private theorem halves (w : BitVec 32) (j : Nat) (h : j < 21) :
    (w.extractLsb' 5 19 ++ w.extractLsb' 29 2 : BitVec 21).getLsbD j =
      if j < 2 then w.getLsbD (29 + j) else w.getLsbD (3 + j) := by
  rw [BitVec.getLsbD_append]
  split
  · rename_i a; rw [BitVec.getLsbD_extractLsb']; simp [a]
  · rename_i a
    rw [BitVec.getLsbD_extractLsb',show 5 + (j - 2) = 3 + j by omega]
    simp [show j - 2 < 19 by omega]

/-- `adrp` with the page distance that the reference computes. -/
theorem page {base word : BitVec 32} {at_ target : Int}
    (opcode : MachoLink.Reloc.isAdrp (BitVec.ofNat 32 base.toNat) = true)
    (kept : word &&& 0x9f00001f#32 = base &&& 0x9f00001f#32)
    (field : (word.extractLsb' 5 19 ++ word.extractLsb' 29 2 : BitVec 21) =
      BitVec.ofInt 21 ((pageOf target - pageOf at_) / 4096))
    (near : -1048576 ≤ (pageOf target - pageOf at_) / 4096 ∧ (pageOf target - pageOf at_) / 4096 < 1048576) :
    Form.page.write base.toNat at_ target = .ok word.toNat := by
  have fit : fits 21 ((pageOf target - pageOf at_) / 4096) = true := by
    simp only [fits,decide_eq_true_eq]; exact near
  simp only [Form.write,opcode,fit,even rfl]
  change Except.ok _ = Except.ok _
  rw [← field,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  clear opcode field near fit
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have mask := congrArg (·.getLsbD k) kept
  simp only [BitVec.getLsbD_and] at mask
  rw [MachoLink.Reloc.insert_get _ _ _ _ hk,MachoLink.Reloc.insert_get _ _ _ _ hk,
    BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb']
  by_cases high : 5 ≤ k ∧ k < 5 + 19
  · rw [ite_eq_left high,halves _ _ (by omega),ite_eq_right (by omega),show 3 + (2 + (k - 5)) = k by omega]
    simp [show k - 5 < 19 by omega]
  · by_cases top : 29 ≤ k ∧ k < 29 + 2
    · rw [ite_eq_right high,ite_eq_left top,halves _ _ (by omega),ite_eq_left (by omega),show 29 + (0 + (k - 29)) = k by omega]
      simp [show k - 29 < 2 by omega]
    · rw [ite_eq_right high,ite_eq_right top]
      interval_cases k <;> simp_all

/-- The low twelve bits of the target, in an instruction that counts in units of `2 ^ size` bytes. -/
theorem low {base word : BitVec 32} {at_ target : Int} (size : Nat)
    (scale : MachoLink.Reloc.scale (BitVec.ofNat 32 base.toNat) = some size)
    (aligned : target % 4096 % (2 ^ size : Nat) = 0)
    (is : word = insert base 10 (BitVec.ofInt 12 (target % 4096 / (2 ^ size : Nat)))) :
    Form.low.write base.toNat at_ target = .ok word.toNat := by
  simp only [Form.write,scale,aligned,beq_self_eq_true,even rfl]
  change Except.ok _ = Except.ok _
  rw [is,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- `b` over a distance in words. -/
theorem branch {word : BitVec 32} {at_ target : Int} (aligned : (target - at_) % 4 = 0)
    (near : -134217728 ≤ target - at_ ∧ target - at_ < 134217728)
    (is : word = 0x14000000#32 ||| (BitVec.ofInt 26 ((target - at_) / 4)).setWidth 32) :
    Form.branch.write 0x14000000 at_ target = .ok word.toNat := by
  have fit : fits 26 ((target - at_) / 4) = true := by
    simp only [fits,decide_eq_true_eq]; change -33554432 ≤ _ ∧ _ < 33554432; omega
  simp only [Form.write,aligned,fit,beq_self_eq_true,even rfl,
    show MachoLink.Reloc.isBranch (BitVec.ofNat 32 0x14000000) = true by decide]
  change Except.ok _ = Except.ok _
  rw [is]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [MachoLink.Reloc.insert_get _ _ _ _ hk]
  interval_cases k <;> simp

/-- Every branch instruction can hold such a distance. -/
theorem branch_fits {base : Nat} {at_ target : Int} (kind : MachoLink.Reloc.isBranch (BitVec.ofNat 32 base) = true)
    (aligned : (target - at_) % 4 = 0) (near : -134217728 ≤ target - at_ ∧ target - at_ < 134217728) :
    ∃ v, Form.branch.write base at_ target = .ok v := by
  have fit : fits 26 ((target - at_) / 4) = true := by
    simp only [fits,decide_eq_true_eq]; change -33554432 ≤ _ ∧ _ < 33554432; omega
  simp only [Form.write,aligned,fit,kind,beq_self_eq_true,even rfl]
  exact ⟨_,rfl⟩

/-- Branches that the reference refuses. -/
theorem branch_only {base v : Nat} {at_ target : Int} (h : Form.branch.write base at_ target = .ok v) :
    (target - at_) % 4 = 0 ∧ -134217728 ≤ target - at_ ∧ target - at_ < 134217728 := by
  obtain ⟨_,h⟩ := MachoLink.Reloc.require_then h
  obtain ⟨a,h⟩ := MachoLink.Reloc.require_then h
  obtain ⟨b,_⟩ := MachoLink.Reloc.require_then h
  have a : (target - at_) % 4 = 0 := by simpa using a
  have b : -33554432 ≤ (target - at_) / 4 ∧ (target - at_) / 4 < 33554432 := by simpa [fits] using b
  omega

theorem page_only {base v : Nat} {at_ target : Int} (h : Form.page.write base at_ target = .ok v) :
    -1048576 ≤ (pageOf target - pageOf at_) / 4096 ∧ (pageOf target - pageOf at_) / 4096 < 1048576 := by
  obtain ⟨_,h⟩ := MachoLink.Reloc.require_then h
  obtain ⟨a,_⟩ := MachoLink.Reloc.require_then h
  simpa [fits] using a

theorem relative_only {base past v : Nat} {at_ target : Int} (h : (Form.relative past).write base at_ target = .ok v) :
    v = (BitVec.ofInt 32 (target - (at_ + past))).toNat := by
  obtain ⟨_,h⟩ := MachoLink.Reloc.require_then h
  exact (Except.ok.inj h).symm

theorem quarter (x : BitVec 64) : BitVec.ofInt 26 (x.toInt / 4) = (x.sshiftRight 2).setWidth 26 := by
  have e : x.toInt / 4 = (x.sshiftRight 2).toInt := by
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt,BitVec.toNat_setWidth,BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

/-- The word distance in a branch, as code that shifts a byte distance finds it. -/
theorem branch_field (x : BitVec 64) :
    (x.sshiftRight 2).setWidth 32 &&& 0x3ffffff#32 = (BitVec.ofInt 26 (x.toInt / 4)).setWidth 32 := by
  rw [quarter]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  interval_cases k <;> simp

theorem fourth (x : BitVec 64) : x &&& 3#64 = 0#64 ↔ x.toInt % 4 = 0 := by
  have low : (x &&& 3#64).toNat = x.toNat % 4 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [BitVec.toNat_inj.symm,low,BitVec.toInt_eq_toNat_cond]
  change _ = 0 ↔ _
  split_ifs <;> omega

end MachoWords
