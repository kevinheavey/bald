import LinkReferenceLoongArch
import LinkReferenceArchOutput

/-! Recover the original branch displacement, address and register
operands from the LoongArch instruction bit fields. -/
namespace LinkReference.LoongArch
open Arch LinkObjects LinkPlan Relr.Elf

private theorem scale_read {d n x} (size : n = 65536 ∨ n = 2097152 ∨ n = 67108864 ∨ n = 1048576)
    (ok : scaled d n = .ok x) : x < n ∧ 4 * signed x n = d := by
  obtain ⟨_,check,done⟩ := bind_read ok
  have bounds := checked check
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bounds
  cases done
  rcases size with rfl|rfl|rfl|rfl <;> unfold signed <;> split <;> omega

theorem branch_read {code inst d w} (ok : branch code inst d = .ok w) :
    w < 2^32 ∧ w/67108864 = inst/67108864 ∧ branchDelta code w = d ∧
    (code = 64 → w%1024 = inst%1024) ∧ (code = 65 → w/32%32 = inst/32%32) := by
  unfold branch at ok
  dsimp only at ok
  split at ok
  · rename_i kind
    obtain ⟨_,test,step⟩ := bind_read ok
    have op := checked test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨x,enc,done⟩ := bind_read step
    cases done
    obtain ⟨small,eq⟩ := scale_read (.inl rfl) enc
    simp [branchDelta,beq_iff_eq.mp kind]
    rw [show (inst/67108864*67108864 + inst%1024 + x*1024)/1024%65536 = x by omega,eq]
    omega
  split at ok
  · rename_i kind
    obtain ⟨_,test,step⟩ := bind_read ok
    have op := checked test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨x,enc,done⟩ := bind_read step
    cases done
    obtain ⟨small,eq⟩ := scale_read (.inr (.inl rfl)) enc
    let y := inst/67108864*67108864 + inst/32%32*32 + x%65536*1024 + x/65536
    have hi : y%32 = x/65536 := by unfold y; omega
    have words : y/1024 = inst/67108864*65536 + x%65536 := by unfold y; omega
    have regs : y/32 = inst/67108864*2097152 + inst/32%32 + x%65536*32 := by unfold y; omega
    have lo : y/1024%65536 = x%65536 := by rw [words,Nat.mul_add_mod_self_right,Nat.mod_mod]
    have field : y%32*65536 + y/1024%65536 = x := by rw [hi,lo]; omega
    simp [branchDelta,beq_iff_eq.mp kind]
    have keep : y/32%32 = inst/32%32 := by
      rw [regs,Nat.add_mul_mod_self_right,
        show inst/67108864*2097152 = inst/67108864*65536*32 by rw [Nat.mul_assoc],
        Nat.mul_add_mod_self_right,Nat.mod_mod]
    rw [field,eq,keep]
    omega
  obtain ⟨_,test,step⟩ := bind_read ok
  have op := checked test
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at op
  obtain ⟨x,enc,done⟩ := bind_read step
  cases done
  obtain ⟨small,eq⟩ := scale_read (.inr (.inr (.inl rfl))) enc
  let y := inst/67108864*67108864 + x%65536*1024 + x/65536
  have hi : y%1024 = x/65536 := by unfold y; omega
  have words : y/1024 = inst/67108864*65536 + x%65536 := by unfold y; omega
  have lo : y/1024%65536 = x%65536 := by rw [words,Nat.mul_add_mod_self_right,Nat.mod_mod]
  have field : y%1024*65536 + y/1024%65536 = x := by rw [hi,lo]; omega
  simp [branchDelta,op.1]
  rw [field,eq]
  omega

private theorem upper_read (op : Nat) {rd : Nat} {n : Int} (reg : rd < 32)
    (range : -524288 ≤ n ∧ n < 524288) :
    upper op rd n / 33554432 = op ∧ upper op rd n % 32 = rd ∧
      highValue (upper op rd n) = n := by
  have imm : upper op rd n / 32 % 1048576 = (n % 1048576).toNat := by unfold upper; omega
  rw [highValue,imm]
  unfold upper signed
  split <;> omega

theorem pcaddi_read {rd delta w} (reg : rd < 32) (ok : pcaddi rd delta = .ok w) :
    w/33554432 = 12 ∧ w%32 = rd ∧ highValue w * 4 = delta := by
  obtain ⟨x,enc,done⟩ := bind_read ok
  cases done
  obtain ⟨small,eq⟩ := scale_read (.inr (.inr (.inr rfl))) enc
  simp only [upper,highValue]
  rw [show (12*33554432 + (↑x % (1048576 : Int)).toNat*32 + rd)/32%1048576 = x by omega]
  omega

theorem page_read {hi lo pc dest a b} (u : page hi pc dest = .ok a)
    (v : low12 lo dest = .ok b) :
    a/33554432 = 13 ∧ a%32 = hi%32 ∧ b/4194304 = lo/4194304 ∧ b%1024 = lo%1024 ∧
      pageAddress pc a b = dest := by
  obtain ⟨_,_,next⟩ := bind_read u
  obtain ⟨_,bound,done⟩ := bind_read next
  cases done
  obtain ⟨_,_,done⟩ := bind_read v
  cases done
  obtain ⟨op,reg,value⟩ := upper_read 13 (rd := hi%32) (by omega) (of_decide_eq_true (checked bound))
  let y := lo/4194304*4194304 + (dest%4096).toNat*1024 + lo%1024
  have imm : y/1024%4096 = (dest%4096).toNat := by unfold y; omega
  refine ⟨op,reg,by omega,by omega,?_⟩
  rw [pageAddress,value,imm]
  unfold signed
  split <;> omega

theorem call_read {code original d hi lo}
    (ok : callPair code original d = .ok (hi,lo)) :
    hi%32 = original%32 ∧ lo%1024 = original/2^32%1024 ∧ callDelta code hi lo = d := by
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,bound,done⟩ := bind_read next
  have yes := checked bound
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  have even := beq_iff_eq.mp yes.1
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at done
  obtain ⟨rfl,rfl⟩ := done
  obtain ⟨_,reg,value⟩ := upper_read (if code == 110 then 15 else 14)
    (rd := original%2^32%32) (by omega) yes.2
  rw [callDelta,value,reg]
  split <;> unfold signed <;> split <;> omega

end LinkReference.LoongArch
