import LinkReferenceRiscVFields

/-! Decode the discontiguous immediate fields in RV64 branch, load
and store instructions without using the relocation operands. -/
namespace LinkReference.RiscV
open LinkObjects

def storeImmediate (w : Nat) : Nat := w / 33554432 * 32 + w / 128 % 32

theorem store_read (inst : Nat) (delta : Int) :
    let w := storeLow inst delta
    w < 2^32 ∧ w % 128 = inst % 128 ∧ w / 4096 % 8192 = inst / 4096 % 8192 ∧
      storeImmediate w = (delta % 4096).toNat := by
  simp only [storeLow,storeImmediate,Nat.reducePow]
  omega

private theorem unpack {w d x m y : Nat} (h : w / d = x + m * y) (lo : x < m) :
    w / d % m = x ∧ w / (d*m) = y := by
  rw [← Nat.div_div_eq_div_mul,h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt lo,Nat.zero_add]
  exact ⟨rfl,rfl⟩

def branchDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 2147483648 * 4096 + w / 128 % 2 * 2048 +
    w / 33554432 % 64 * 32 + w / 256 % 16 * 2)
  if raw < 4096 then raw else raw - 8192

private theorem branch_join (x : Nat) (even : x % 2 = 0) :
    x/4096*4096 + x/2048%2*2048 + x/32%64*32 + x/2%16*2 = x := by
  have t := Nat.mod_add_div (x/2) 16
  have u := Nat.mod_add_div (x/32) 64
  have v := Nat.mod_add_div (x/2048) 2
  simp only [Nat.div_div_eq_div_mul,Nat.reduceMul] at t u v
  omega

private theorem branch_signed (delta : Int) (range : -4096 ≤ delta ∧ delta < 4096) :
    let raw : Int := ↑(delta % 8192).toNat
    (if raw < 4096 then raw else raw - 8192) = delta := by
  dsimp only
  split <;> omega

theorem branch_read {inst delta w} (ok : branch inst delta = .ok w) :
    w % 128 = 0x63 ∧ w / 4096 % 8192 = inst / 4096 % 8192 ∧ branchDelta w = delta := by
  obtain ⟨_,first,more⟩ := bind_read ok
  have op := checked first
  simp only [Bool.and_eq_true,beq_iff_eq] at op
  obtain ⟨_,last,done⟩ := bind_read more
  have range := checked last
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at range
  cases done
  let x := (delta % 8192).toNat
  let w := inst % 128 + x/2048%2*128 + x/2%16*256 + inst/4096%8192*4096 +
    x/32%64*33554432 + x/4096*2147483648
  have h : w / 128 = x/2048%2 + 2*(x/2%16 + 16*(inst/4096%8192 +
      8192*(x/32%64 + 64*(x/4096)))) := by unfold w; omega
  obtain ⟨a,h⟩ := unpack h (by omega)
  obtain ⟨b,h⟩ := unpack h (by omega)
  obtain ⟨c,h⟩ := unpack h (by omega)
  obtain ⟨d,e⟩ := unpack h (by omega)
  simp only [Nat.reduceMul] at b c d e
  refine ⟨?_,c,?_⟩
  · change w % 128 = 99
    unfold w
    omega
  change branchDelta w = delta
  unfold branchDelta
  rw [a,b,d,e]
  rw [branch_join x (by unfold x; omega)]
  exact branch_signed delta range.2

def cbDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 4096 % 2 * 256 + w / 32 % 4 * 64 +
    w / 4 % 2 * 32 + w / 1024 % 4 * 8 + w / 8 % 4 * 2)
  if raw < 256 then raw else raw - 512

private theorem cb_join (x : Nat) (even : x % 2 = 0) :
    x/256*256 + x/64%4*64 + x/32%2*32 + x/8%4*8 + x/2%4*2 = x := by
  have t := Nat.mod_add_div (x/2) 4
  have u := Nat.mod_add_div (x/8) 4
  have v := Nat.mod_add_div (x/32) 2
  have z := Nat.mod_add_div (x/64) 4
  simp only [Nat.div_div_eq_div_mul,Nat.reduceMul] at t u v z
  omega

private theorem cb_signed (delta : Int) (range : -256 ≤ delta ∧ delta < 256) :
    let raw : Int := ↑(delta % 512).toNat
    (if raw < 256 then raw else raw - 512) = delta := by
  dsimp only
  split <;> omega

theorem cb_read {inst delta w} (ok : cb inst delta = .ok w) :
    w / 8192 = inst / 8192 ∧ w / 128 % 8 = inst / 128 % 8 ∧ cbDelta w = delta := by
  obtain ⟨_,first,more⟩ := bind_read ok
  have op := checked first
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at op
  obtain ⟨_,last,done⟩ := bind_read more
  have range := checked last
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at range
  cases done
  let x := (delta % 512).toNat
  let w := inst/8192*8192 + inst/128%8*128 + 1 + x/32%2*4 + x/2%4*8 +
    x/64%4*32 + x/8%4*1024 + x/256*4096
  have h : w / 4 = x/32%2 + 2*(x/2%4 + 4*(x/64%4 + 4*(inst/128%8 +
      8*(x/8%4 + 4*(x/256 + 2*(inst/8192)))))) := by unfold w; omega
  obtain ⟨a,h⟩ := unpack h (by omega)
  obtain ⟨b,h⟩ := unpack h (by omega)
  obtain ⟨c,h⟩ := unpack h (by omega)
  obtain ⟨d,h⟩ := unpack h (by omega)
  obtain ⟨e,h⟩ := unpack h (by omega)
  obtain ⟨f,g⟩ := unpack h (by unfold x; omega)
  simp only [Nat.reduceMul] at b c d e f g
  refine ⟨g,d,?_⟩
  change cbDelta w = delta
  unfold cbDelta
  rw [a,b,c,e,f]
  rw [cb_join x (by unfold x; omega)]
  exact cb_signed delta range.2

def cjDelta (w : Nat) : Int :=
  let raw : Int := ↑(w / 4096 % 2 * 2048 + w / 256 % 2 * 1024 +
    w / 512 % 4 * 256 + w / 64 % 2 * 128 + w / 128 % 2 * 64 +
    w / 4 % 2 * 32 + w / 2048 % 2 * 16 + w / 8 % 8 * 2)
  if raw < 2048 then raw else raw - 4096

private theorem cj_join (x : Nat) (even : x % 2 = 0) :
    x/2048*2048 + x/1024%2*1024 + x/256%4*256 + x/128%2*128 +
      x/64%2*64 + x/32%2*32 + x/16%2*16 + x/2%8*2 = x := by
  have s := Nat.mod_add_div (x/2) 8
  have t := Nat.mod_add_div (x/16) 2
  have u := Nat.mod_add_div (x/32) 2
  have v := Nat.mod_add_div (x/64) 2
  have y := Nat.mod_add_div (x/128) 2
  have z := Nat.mod_add_div (x/256) 4
  have q := Nat.mod_add_div (x/1024) 2
  simp only [Nat.div_div_eq_div_mul,Nat.reduceMul] at s t u v y z q
  omega

private theorem cj_signed (delta : Int) (range : -2048 ≤ delta ∧ delta < 2048) :
    let raw : Int := ↑(delta % 4096).toNat
    (if raw < 2048 then raw else raw - 4096) = delta := by
  dsimp only
  split <;> omega

theorem cj_read {delta w} (ok : cj delta = .ok w) :
    w / 8192 = 5 ∧ w % 4 = 1 ∧ cjDelta w = delta := by
  obtain ⟨_,last,done⟩ := bind_read ok
  have range := checked last
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,near] at range
  cases done
  let x := (delta % 4096).toNat
  let w := 40961 + x/32%2*4 + x/2%8*8 + x/128%2*64 + x/64%2*128 +
    x/1024%2*256 + x/256%4*512 + x/16%2*2048 + x/2048*4096
  have h : w / 4 = x/32%2 + 2*(x/2%8 + 8*(x/128%2 + 2*(x/64%2 +
      2*(x/1024%2 + 2*(x/256%4 + 4*(x/16%2 + 2*(x/2048 + 2*5))))))) := by
    unfold w
    omega
  obtain ⟨a,h⟩ := unpack h (by omega)
  obtain ⟨b,h⟩ := unpack h (by omega)
  obtain ⟨c,h⟩ := unpack h (by omega)
  obtain ⟨d,h⟩ := unpack h (by omega)
  obtain ⟨e,h⟩ := unpack h (by omega)
  obtain ⟨f,h⟩ := unpack h (by omega)
  obtain ⟨g,h⟩ := unpack h (by omega)
  obtain ⟨k,l⟩ := unpack h (by unfold x; omega)
  simp only [Nat.reduceMul] at b c d e f g k l
  refine ⟨l,?_,?_⟩
  · change w % 4 = 1
    unfold w
    omega
  change cjDelta w = delta
  unfold cjDelta
  rw [a,b,c,d,e,f,g,k]
  rw [cj_join x (by unfold x; omega)]
  exact cj_signed delta range.2

end LinkReference.RiscV
