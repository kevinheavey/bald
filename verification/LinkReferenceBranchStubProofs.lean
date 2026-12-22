import LinkReferenceBranchInterior
import LinkReferenceLoongArchProofs
import LinkReferencePPC64Proofs

/-! Recover all 64 address bits from the four immediate fields used
by each indirect jump. In particular the top bit need not be zero. -/
namespace LinkReference.Arch.BranchStub

theorem power_roundtrip (x : Nat) (fits : x < 2^64) :
    let ws := powerWords x
    powerTarget ws[0]! ws[1]! ws[3]! ws[4]! = x := by
  simp [powerWords,powerTarget]
  omega

theorem loong_roundtrip (x : Nat) (fits : x < 2^64) :
    let ws := loongWords x
    loongTarget ws[0]! ws[1]! ws[2]! ws[3]! = x := by
  simp [loongWords,loongTarget]
  omega

/-- The restore check excludes the destination of every relative
PowerPC branch, including conditional and linking forms. -/
theorem restore_disjoint {code inst delta w pc off}
    (ok : PPC64.branch code inst delta = .ok w) (safe : avoidsRestore off pc w) :
    (pc : Int) + delta ≠ off := by
  obtain ⟨_,top,_,target⟩ := PPC64.branch_read ok
  obtain ⟨_,opcode,_⟩ := LinkObjects.bind_read ok
  have op := LinkObjects.checked opcode
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at op
  have kind : w / 67108864 = if code = 11 then 16 else 18 := by
    simp only [PPC64.bound,beq_iff_eq] at top
    split at top <;> rename_i h <;> simp [h] at op ⊢ <;> omega
  rw [← target]
  by_cases h : code = 11 <;>
    simp [avoidsRestore,kind,h,PPC64.branchDelta,PPC64.bound] at safe ⊢ <;>
    exact safe.2

/-- The guard skips all padding and the complete transfer. The body
begins four bytes into the reservation, before the original test. -/
theorem guarded {power : Bool} {align width inst : Nat} (positive : 0 < align)
    (ok : branch power (Packing.roundTo align (4+width)) = .ok inst) :
    let n := Packing.roundTo align (4+width)
    4+width ≤ n ∧ n % align = 0 ∧
    if power then inst/67108864 = 18 ∧ inst%4 = 0 ∧ PPC64.branchDelta 10 inst = n
    else inst/67108864 = 20 ∧ LoongArch.branchDelta 66 inst = n := by
  obtain ⟨room,aligned,_⟩ := Packing.rounded positive (4+width)
  refine ⟨room,aligned,?_⟩
  cases power with
  | false =>
    obtain ⟨_,op,target,_⟩ := LoongArch.branch_read (code := 66) (inst := 0x50000000) ok
    exact ⟨op,target⟩
  | true =>
    obtain ⟨_,op,link,target⟩ := PPC64.branch_read (code := 10) (inst := 0x48000000) ok
    exact ⟨op,link,target⟩

end LinkReference.Arch.BranchStub
