import LinkReferenceAArch64

/-! Read the encoded instruction fields back as signed displacements.
These decoders do not use the original relocation or its addend. -/
namespace LinkReference.AArch64

def branchDelta (inst : Nat) : Int :=
  let imm : Int := inst % 67108864
  (if imm < 33554432 then imm else imm - 67108864) * 4

theorem branch_exact (opcode : Nat) (delta : Int) (inst : Nat) :
    branch opcode delta = .ok inst ↔
      delta % 4 = 0 ∧ -134217728 ≤ delta ∧ delta < 134217728 ∧
      inst = opcode * 67108864 + (delta / 4 % 67108864).toNat := by
  simp only [branch,Relr.Elf.need,inRange,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bind.bind,Except.bind,pure,Except.pure,Int.reducePow,Nat.reducePow]
  by_cases h : delta % 4 = 0 ∧ -134217728 ≤ delta ∧ delta < 134217728
  · rw [ite_eq_left h]
    simp only [Except.ok.injEq]
    omega
  · rw [ite_eq_right h]
    simp only [reduceCtorEq,false_iff]
    exact fun a => h ⟨a.1,a.2.1,a.2.2.1⟩

theorem branch_read {opcode delta inst} (ok : branch opcode delta = .ok inst) :
    inst / 67108864 = opcode ∧ branchDelta inst = delta := by
  obtain ⟨align,lo,hi,rfl⟩ := (branch_exact ..).mp ok
  unfold branchDelta
  dsimp only
  split <;> omega

def pageDelta (inst : Nat) : Int :=
  let imm : Int := ↑((inst / 32 % 524288) * 4 + inst / 536870912 % 4)
  if imm < 1048576 then imm else imm - 2097152

theorem adrp_read {rd pages inst} (reg : rd < 32) (ok : adrp rd pages = .ok inst) :
    inst % 32 = rd ∧ pageDelta inst = pages := by
  simp only [adrp,Relr.Elf.need,decide_eq_true_eq,Bind.bind,Except.bind,pure,Except.pure,
    Int.reducePow,Nat.reducePow] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  let imm := (pages % 2097152).toNat
  have bound : imm < 2097152 := by unfold imm; omega
  let x := 2415919104 + imm % 4 * 536870912 + imm / 4 * 32 + rd
  have hi : x / 32 = 75497472 + imm % 4 * 16777216 + imm / 4 := by unfold x; omega
  have lo : x / 536870912 = 4 + imm % 4 := by unfold x; omega
  have bits : x / 32 % 524288 = imm / 4 := by
    rw [hi,show 75497472 + imm % 4 * 16777216 + imm / 4 =
      imm / 4 + (144 + imm % 4 * 32) * 524288 by omega,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  change x % 32 = rd ∧ pageDelta x = pages
  refine ⟨by unfold x; omega,?_⟩
  unfold pageDelta
  rw [bits,lo]
  dsimp only
  unfold imm
  split <;> omega

theorem low_read {inst scale addr out} (size : scale = 1 ∨ scale = 2 ∨ scale = 4 ∨ scale = 8)
    (ok : low inst scale addr = .ok out) :
    out / 4194304 = inst / 4194304 ∧ out % 1024 = inst % 1024 ∧
      (out / 1024 % 4096) * scale = addr % 4096 := by
  simp only [low,Relr.Elf.need,beq_iff_eq,Bind.bind,Except.bind,pure,Except.pure,Nat.reducePow] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  rcases size with rfl | rfl | rfl | rfl <;> omega

end LinkReference.AArch64

namespace LinkReference.Arch
open LinkObjects LinkPlan LinkLayout Relr.Elf

theorem machine_read {arch j b} (ok : (image arch j).encode = some b) :
    number b 18 2 = arch.machine ∧ number b 48 4 = arch.flags := by
  have present := (Runtime.Image.correct ok).1.2
  exact ⟨present ⟨18,2,arch.machine⟩ (by simp [image,Directory.cells,directory,elfHeader]),
    present ⟨48,4,arch.flags⟩ (by simp [image,Directory.cells,directory,elfHeader])⟩

/-- Instruction decoders can reason about words read from the actual
output, using membership in the final live plan. -/
theorem word_read {arch j b owner offset inst} (ok : (image arch j).encode = some b)
    (mem : word owner offset inst ∈ sites j.source (oracle j.source.input))
    (fits : inst < 2^32) :
    number b ((atId (layout j) owner).file + offset) 4 = inst := by
  have valid := (Runtime.Image.correct ok).2.valid
  have field := List.mem_map_of_mem (f := place (layout j) (oracle j.source.input)) mem
  have read := raw_ok valid field
  change number b ((atId (layout j) owner).file + offset) 4 =
    ((0 + (inst : Int) - 0) % 4294967296).toNat at read
  omega

end LinkReference.Arch
