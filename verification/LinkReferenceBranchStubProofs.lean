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

/-- An unrelocated branch accepted at the cut has exactly the
same displacement after the reservation. -/
theorem fixed_delta {size cut pc delta} (n owner : Nat) (ok : fixedDelta size cut pc delta) :
    let g : Interior.Gap := ⟨owner,cut,n⟩
    ↑(g.move owner pc) + delta = (g.move owner (↑pc + delta).toNat : Int) := by
  simp [fixedDelta] at ok
  simp only [Interior.Gap.move,beq_self_eq_true,Bool.true_and,decide_eq_true_eq]
  split <;> split <;> omega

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
