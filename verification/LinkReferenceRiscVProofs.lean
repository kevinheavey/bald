import LinkReferenceRiscV

namespace LinkReference.RiscV

def jalDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 2147483648 * 1048576 + w / 4096 % 256 * 4096 +
    w / 1048576 % 2 * 2048 + w / 2097152 % 1024 * 2)
  if raw < 1048576 then raw else raw - 2097152

private theorem fields (rd a b c d : Nat) (reg : rd < 32) (ha : a < 256) (hb : b < 2)
    (hc : c < 1024) (hd : d < 2) :
    let w := 111 + rd * 128 + a * 4096 + b * 1048576 + c * 2097152 + d * 2147483648
    w < 4294967296 ∧ w % 4096 = 111 + rd * 128 ∧ w / 4096 % 256 = a ∧
      w / 1048576 % 2 = b ∧ w / 2097152 % 1024 = c ∧ w / 2147483648 = d := by
  intro w
  have x : w / 4096 = a + b * 256 + c * 512 + d * 524288 := by unfold w; omega
  have y : w / 1048576 = b + c * 2 + d * 2048 := by unfold w; omega
  have z : w / 2097152 = c + d * 1024 := by unfold w; omega
  rw [x,y,z]
  unfold w
  omega

private theorem join (x : Nat) (even : x % 2 = 0) :
    x / 1048576 * 1048576 + x / 4096 % 256 * 4096 +
      x / 2048 % 2 * 2048 + x / 2 % 1024 * 2 = x := by
  have a := Nat.mod_add_div (x / 4096) 256
  have b := Nat.mod_add_div (x / 2048) 2
  have c := Nat.mod_add_div (x / 2) 1024
  simp only [Nat.div_div_eq_div_mul,Nat.reduceMul] at a b c
  omega

private theorem signed (delta : Int) (range : -1048576 ≤ delta ∧ delta < 1048576) :
    let raw := ((delta % 2097152).toNat : Int)
    (if raw < 1048576 then raw else raw - 2097152) = delta := by
  dsimp only
  split <;> omega

theorem jal_read {rd delta w} (reg : rd < 32) (ok : jal rd delta = .ok w) :
    w < 2^32 ∧ w % 4096 = 111 + rd * 128 ∧ jalDelta w = delta := by
  simp only [jal,Relr.Elf.need,reachable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bind.bind,Except.bind,pure,Except.pure,Nat.reducePow] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  let imm := (delta % 2097152).toNat
  have bound : imm < 2097152 := by unfold imm; omega
  obtain ⟨fits,opcode,a,b,c,d⟩ := fields rd (imm/4096%256) (imm/2048%2) (imm/2%1024)
    (imm/1048576) reg (by omega) (by omega) (by omega) (by omega)
  refine ⟨fits,opcode,?_⟩
  unfold jalDelta
  rw [a,b,c,d]
  have even : imm % 2 = 0 := by unfold imm; omega
  rw [join imm even]
  exact signed delta (by omega)

def pairDelta (a b : Nat) : Int :=
  let hi : Int := ↑(a / 4096)
  let lo : Int := ↑(b / 1048576)
  (if hi < 524288 then hi else hi - 1048576) * 4096 +
    (if lo < 2048 then lo else lo - 4096)

theorem pair_read {upper lower delta a b} (ok : pair upper lower delta = .ok (a,b)) :
    a % 4096 = upper % 4096 ∧ b % 1048576 = lower % 1048576 ∧ pairDelta a b = delta := by
  simp only [pair,Relr.Elf.need,decide_eq_true_eq,Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  split at h <;> try contradiction
  unfold pairDelta
  dsimp only
  split <;> split <;> omega

/-- When the deleted words are disjoint, the original return label
immediately following a relaxed pair becomes the return PC of its JAL. -/
theorem return_pc (r : Arch.Fixup) (others : List Arch.Fixup)
    (apart : ∀ s ∈ others, s.owner = r.owner →
      s.offset + 8 ≤ r.offset ∨ r.offset + 8 ≤ s.offset)
    (room : 4 * (others.filter fun s => s.owner == r.owner &&
      s.offset+8 ≤ r.offset).length ≤ r.offset) :
    shift (r :: others) r.owner (r.offset+8) = shift (r :: others) r.owner r.offset + 4 := by
  have eq : (others.filter fun s => s.owner == r.owner && s.offset+8 ≤ r.offset+8) =
      (others.filter fun s => s.owner == r.owner && s.offset+8 ≤ r.offset) := by
    apply List.filter_congr
    intro s mem
    by_cases same : s.owner = r.owner
    · have h := apart s mem same
      simp only [same,beq_self_eq_true,Bool.true_and]
      congr 1
      apply propext
      omega
    · simp [show (s.owner == r.owner) = false by simp [beq_eq_false_iff_ne,same]]
  simp only [shift,List.filter_cons,beq_self_eq_true,Bool.true_and,decide_eq_true_eq,eq]
  split <;> split <;> first | omega | (rw [List.length_cons]; omega)

end LinkReference.RiscV
