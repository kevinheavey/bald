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

private theorem imm21_read (top rd : Nat) (delta : Int) (reg : rd < 32)
    (range : -1048576 ≤ delta ∧ delta < 1048576) :
    let imm := (delta % 2097152).toNat
    let w := top*2147483648 + 268435456 + imm % 4 * 536870912 + imm / 4 * 32 + rd
    w % 32 = rd ∧ pageDelta w = delta := by
  let imm := (delta % 2097152).toNat
  have bound : imm < 2097152 := by unfold imm; omega
  let x := top*2147483648 + 268435456 + imm % 4 * 536870912 + imm / 4 * 32 + rd
  have hi : x / 32 = top*67108864 + 8388608 + imm % 4 * 16777216 + imm / 4 := by unfold x; omega
  have lo : x / 536870912 = top*4 + imm % 4 := by unfold x; omega
  have bits : x / 32 % 524288 = imm / 4 := by
    rw [hi,show top*67108864 + 8388608 + imm % 4 * 16777216 + imm / 4 =
      imm / 4 + (top*128 + 16 + imm % 4 * 32) * 524288 by omega,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  change x % 32 = rd ∧ pageDelta x = delta
  refine ⟨by unfold x; omega,?_⟩
  unfold pageDelta
  rw [bits,lo]
  dsimp only
  unfold imm
  split <;> omega

theorem adrp_read {rd pages inst} (reg : rd < 32) (ok : adrp rd pages = .ok inst) :
    inst % 32 = rd ∧ pageDelta inst = pages := by
  simp only [adrp,Relr.Elf.need,decide_eq_true_eq,Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  exact imm21_read 1 rd pages reg (by assumption)

theorem adr_read {rd delta inst} (reg : rd < 32) (ok : adr rd delta = .ok inst) :
    inst % 32 = rd ∧ pageDelta inst = delta := by
  simp only [adr,Relr.Elf.need,decide_eq_true_eq,Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  exact imm21_read 0 rd delta reg (by assumption)

def scaledDelta (w width : Nat) : Int :=
  let raw : Int := ↑(w / 32 % 2^width)
  (if raw < 2^(width-1) then raw else raw - 2^width) * 4

theorem scaled_read {inst width delta w} (size : width = 14 ∨ width = 19)
    (ok : scaled inst width delta = .ok w) :
    w % 32 = inst % 32 ∧ w / (32*2^width) = inst / (32*2^width) ∧
      scaledDelta w width = delta := by
  simp only [scaled,Relr.Elf.need,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  unfold scaledDelta
  rcases size with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Int.reducePow,Nat.reducePow] at * <;>
    split <;> omega

theorem low_read {inst scale addr out} (size : scale = 1 ∨ scale = 2 ∨ scale = 4 ∨ scale = 8 ∨ scale = 16)
    (ok : low inst scale addr = .ok out) :
    out / 4194304 = inst / 4194304 ∧ out % 1024 = inst % 1024 ∧
      (out / 1024 % 4096) * scale = addr % 4096 := by
  simp only [low,Relr.Elf.need,beq_iff_eq,Bind.bind,Except.bind,pure,Except.pure,Nat.reducePow] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  rcases size with rfl | rfl | rfl | rfl | rfl <;> omega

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

theorem byte_read {arch j b owner offset value} (ok : (image arch j).encode = some b)
    (mem : ⟨owner,offset,.literal,none,value,false⟩ ∈ sites j.source (oracle j.source.input))
    (fits : value < 256) :
    bytes b ((atId (layout j) owner).file + offset) = value := by
  have valid := (Runtime.Image.correct ok).2.valid
  have field := List.mem_map_of_mem (f := place (layout j) (oracle j.source.input)) mem
  have read := raw_ok valid field
  change number b ((atId (layout j) owner).file + offset) 1 =
    ((0 + (value : Int) - 0) % 256).toNat at read
  simp [number,Relr.Store.read,Relr.value] at read
  omega

theorem half_read {arch j b owner offset value} (ok : (image arch j).encode = some b)
    (mem : ∀ s ∈ half owner offset value, s ∈ sites j.source (oracle j.source.input))
    (fits : value < 65536) :
    number b ((atId (layout j) owner).file + offset) 2 = value := by
  have lo := byte_read (value := value % 256) (owner := owner) (offset := offset) ok
    (mem _ (by simp [half])) (by omega)
  have hi := byte_read (value := value / 256) (owner := owner) (offset := offset+1) ok
    (mem _ (by simp [half])) (by omega)
  simp [number,Relr.Store.read,Relr.value,show List.range 2 = [0,1] by rfl,Nat.add_assoc,lo,hi]
  omega

end LinkReference.Arch
