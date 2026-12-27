import DriverPcContentsLoads
import DriverPairEquality

/-! Instantiate the row and the six-atom check together. For rejection
use a witness-independent test on the bytes, even if places change. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open SystemLink.Meaning LinkReference.Equivalence DriverPositiveExample
open DriverFieldTransfer.Controls DriverPairEquality
namespace DriverPcContents
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option cbv.maxSteps 100000000

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

theorem observed : Image PC.places PC.opened 0x401000 0x402000 0x402001 := by
  refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,4104,?_,?_⟩,⟨?_,8192,?_,?_⟩,⟨?_,8193,?_,?_⟩⟩
  all_goals decide_cbv

theorem opened : Headers PC.places PC.opened PC.file 0 := by
  refine ⟨DriverFeaturePair.read,?_,?_,?_,?_,?_,DriverFeaturePair.noProperty,?_⟩
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · rw [PC.file_is]; exact PC.permissions
  · rw [PC.file_is,PC.headers]; simp
  · decide_cbv

theorem live (M I : Bool) :
    ∃ u : Slice Std.U8,
      row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      FieldsWritten.Stored PC.case 0x401000 u.val ∧
      DriverOwesJoin.Contents ⟨PC.program.grown [],PC.places,PC.opened⟩ ∧
      Delivers .contents ⟨PC.program.grown [],PC.places,PC.opened⟩ := by
  obtain ⟨_,u,run,_,stored,_⟩ := DriverFieldTransfer.Controls.live M I
  exact ⟨u,run,stored,written (S := sec) opened observed settled ordinary rfl rfl run stored⟩

/-- Exercise the job-offset interface on the two actual loads. -/
private def positioned : Section (σ := Unit) :=
  {sec with job := {sec.job with output := ⟨4096#usize,8#usize⟩}}

theorem loads (M I : Bool) :
    ∃ u, row.Section.row M false I lookup positioned () false src record = ok (.Ok false,(),false,u) ∧
      DriverOwesJoin.Contents ⟨PC.program.grown [],PC.places,PC.opened⟩ := by
  have static : Apply.Settled positioned := by constructor <;> rfl
  have symbol : Apply.Plainly lookup () positioned 2#u32 0x401008#u64 :=
    ⟨ordinary.value,ordinary.flag,ordinary.own,ordinary.nonzero⟩
  obtain ⟨u,run,bytes⟩ := emit M I static symbol rfl rfl
  refine ⟨u,run,fromLoads (S := positioned) (target := 0x401008#u64) (q := 8192) opened
    observed.left observed.right
    observed.dataA observed.dataB static symbol rfl rfl run ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · change PC.opened.view.allows 5 0x401000 9 = true
    decide_cbv
  · decide_cbv
  · change PC.opened.view.offset PC.file 0x401000 9 = some 4096
    decide_cbv
  · decide_cbv
  · rw [bytes]
    obtain ⟨p,near,all⟩ := copied
    have mapped : PC.case.near 0x401000 8 = some 4096 := by decide_cbv
    have eq : p = 4096 := Option.some.inj (near.symm.trans mapped)
    subst p
    exact all
  · change Relr.Elf.bytes PC.file 4104 = 195
    decide_cbv
  · decide_cbv
  · decide_cbv

theorem reject {b : ByteArray} {p t q : Nat} (hit : probe b = some (p,t,q))
    (bad : Relr.Elf.number b (p+3) 4 = 0 ∨ q = p+7 ∨ Relr.Elf.bytes b q ≠ 195) :
    ¬ Means PC.program b := by
  intro ok
  obtain ⟨i,j,k,found,apart,ret,nz,_⟩ := necessary ok
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans found)) |>.imp_right Prod.mk.inj
  rcases bad with zero | self | wrong
  · exact nz zero
  · omega
  · exact wrong ret

private def clearByte (j : Nat) := PC.file.set! j 0

private theorem clearSize (j : Nat) : (clearByte j).size = PC.file.size :=
  ByteArray.size_set! _ _ _

private theorem clearRead (j i : Nat) :
    Relr.Elf.bytes (clearByte j) i = if j = i then 0 else Relr.Elf.bytes PC.file i := by
  unfold Relr.Elf.bytes
  by_cases h : i < PC.file.size
  · rw [dite_eq_left (by rw [clearSize]; exact h),dite_eq_left h]
    split
    · subst j
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_self PC.file i 0 h)
    · rename_i ne
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_ne PC.file j i 0 ne h)
  · rw [dite_eq_right (by rw [clearSize]; exact h),dite_eq_right h,ite_self]

attribute [local cbv_opaque] clearByte
attribute [local cbv_eval] clearSize clearRead

/-- With a zero displacement the caller's own RET is still present,
but no choice of bases can turn it into the other contribution. -/
theorem selfTarget :
    let bad := clearByte 4099
    probe bad = some (4096,0x401007,4103) ∧ Relr.Elf.bytes bad 4103 = 195 ∧
      Relr.Elf.number bad 4099 4 = 0 ∧ ¬ Means PC.program bad := by
  dsimp only
  have hit : probe (clearByte 4099) = some (4096,0x401007,4103) := by decide_cbv
  exact ⟨hit,by decide_cbv,by decide_cbv,reject hit (.inr (.inl rfl))⟩

theorem lostRet :
    let bad := clearByte 4104
    probe bad = some (4096,0x401008,4104) ∧ Relr.Elf.number bad 4099 4 = 1 ∧
      ¬ Means PC.program bad := by
  dsimp only
  have hit : probe (clearByte 4104) = some (4096,0x401008,4104) := by decide_cbv
  exact ⟨hit,by decide_cbv,reject hit (.inr (.inr (by decide_cbv)))⟩

#print axioms observed
#print axioms opened
#print axioms live
#print axioms loads
#print axioms reject
#print axioms selfTarget
#print axioms lostRet
end
end DriverPcContents
