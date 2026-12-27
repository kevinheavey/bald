import SystemLinkTidy
import SystemLinkEdit

/-! What the relocation tables and the passes for single machines achieve.
The audit in SystemLinkAudit shows that each field holds its part of a
value. The results here say what the instructions make of the parts. -/
namespace SystemLink
open Std

/-- The parts of a field lie inside it and do not touch each other. -/
def Rule.tidy (r : Rule) : Bool :=
  r.parts.all (fun p => p.to+p.count ≤ 8*r.width && 0 < p.count) &&
    (r.parts.zipIdx.all fun (p,i) => (r.parts.drop (i+1)).all fun q => p.to+p.count ≤ q.to || q.to+q.count ≤ p.to)

-- A literal pattern in a rule table tests the code and transports the
-- selected rule along the equality. Check that rule once, then the tail.
private theorem tidy_case {code k : Nat} {r : Option Rule} {rest : code ≠ k → Option Rule}
    (h : r.all Rule.tidy = true) (t : ∀ e, (rest e).all Rule.tidy = true) :
    (dite (code = k) (Eq.ndrec_symm (motive := fun _ => Option Rule) r)
      rest).all Rule.tidy = true := by
  by_cases e : code = k
  · rw [dite_eq_left e]
    subst code
    exact h
  · rw [dite_eq_right e]
    exact t e

set_option maxRecDepth 100000 in
/-- Every rule of the tables is like that. -/
theorem rules_tidy : ∀ m ∈ Machine.all, ∀ code ∈ List.range 640,
    (m.rule code).all Rule.tidy = true := by
  have small : ∀ code ∈ List.range 640, ¬code ≥ 0x20000000 := by decide +kernel
  intro m _ code hc
  delta Machine.rule
  rw [ite_eq_right (small code hc)]
  cases m
  -- These tables also compute rules from the code. Check their full domain.
  case sparc =>
    exact (show ∀ c ∈ List.range 640, (Sparc.rule c).all Rule.tidy = true by decide +kernel) code hc
  case m68k =>
    exact (show ∀ c ∈ List.range 640, (M68k.rule c).all Rule.tidy = true by decide +kernel) code hc
  case ppc32 =>
    exact (show ∀ c ∈ List.range 640, (Ppc32.rule c).all Rule.tidy = true by decide +kernel) code hc
  case riscv =>
    exact (show ∀ c ∈ List.range 640, (RiscV.rule c).all Rule.tidy = true by decide +kernel) code hc
  all_goals
    dsimp only
    delta X86.rule AArch64.rule LoongArch.rule Power.rule I386.rule Arm.rule S390.rule Sh.rule
    delta X86.rule.match_1 AArch64.rule.match_1 LoongArch.rule.match_1 Power.rule.match_1
      I386.rule.match_1 Arm.rule.match_1 S390.rule.match_1 Sh.rule.match_1
    repeat refine tidy_case rfl (fun _ => ?_)
    rfl

/-- A field gives back the addend of a branch that was stored in it. -/
theorem swap_twice (v : Int) : swapSigns (swapSigns v) = v := by
  let new (i : Nat) := (1 + v / 2^i % 2 + v / 2^24 % 2) % 2
  obtain ⟨w,def_⟩ : ∃ w, w = swapSigns v := ⟨_,rfl⟩
  rw [← def_]
  simp only [swapSigns] at def_ ⊢
  -- Read the two changed bits together, keeping the higher bits intact.
  have bits : w / 2^22 = v / 2^24 * 4 + new 23 * 2 + new 22 := by
    rw [def_, Int.add_mul_ediv_right _ _ (by decide), show (2:Int)^23 = 2 * 2^22 by decide,
      ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by decide)]
    unfold new
    omega
  have read (x a b : Int) (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2)
      (h : w / 2^22 = x * 4 + a * 2 + b) :
      w / 2^22 % 2 = b ∧ w / 2^23 % 2 = a ∧ w / 2^24 = x := by
    clear def_ bits
    refine ⟨?_,?_,?_⟩ <;> omega
  have bound (i : Nat) : 0 ≤ new i ∧ new i < 2 := by
    unfold new
    constructor <;> omega
  obtain ⟨lo, mid, hi⟩ := read _ _ _ (bound 23) (bound 22) bits
  have restore (i : Nat) : (1 + new i + v / 2^24 % 2) % 2 = v / 2^i % 2 := by
    unfold new
    omega
  rw [lo, mid, hi, restore, restore]
  unfold new
  omega

/-- A part reads back as the bits that were stored in it. -/
theorem Part.read_store (p : Part) (word : Nat) (v : Int) :
    p.read (p.erase word + p.take v * 2^p.to) = p.take v := by
  have small : p.take v < 2^p.count := by
    unfold Part.take
    have pos : (0:Int) < 2^p.count := Int.pow_pos (by decide)
    have := Int.emod_lt_of_pos ((v+p.bias) / 2^p.from_) pos
    have cast : ((2^p.count : Nat) : Int) = 2^p.count := by simp
    omega
  unfold Part.erase Part.read
  have pos : 0 < 2^p.to := Nat.pow_pos (by decide)
  generalize 2^p.to = k at *
  generalize 2^p.count = c at *
  rw [Nat.add_mul_div_right _ _ pos]
  have e : (word - word/k % c * k)/k = word/k - word/k % c := by
    have split := Nat.div_add_mod word k
    have rest := Nat.mod_lt word pos
    have le := Nat.mod_le (word/k) c
    have : word - word/k%c*k = (word/k - word/k%c)*k + word%k := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right k le
      rw [Nat.mul_comm k] at split
      omega
    rw [this,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt rest]
    omega
  rw [e]
  have multiple : (word/k - word/k % c) % c = 0 := by
    have := Nat.div_add_mod (word/k) c
    have : word/k - word/k % c = c*(word/k/c) := by omega
    rw [this,Nat.mul_mod_right]
  rw [Nat.add_mod,multiple,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt small]

/-! ## Pairs of instructions -/

/-- AArch64: ADRP gives the page of the target, and the low 12 bits of the
next instruction are its position in the page. -/
theorem AArch64.pair_exact (m : Meaning) (a : Int) (field : Nat) :
    page field + (Value.pageRelative 0).compute m a field + (Value.pageOffset.compute m a field) % 4096 = m.symbol + a := by
  simp only [Value.compute,page]
  omega

/-- The same through the GOT, for the address of the entry. -/
theorem AArch64.slot_pair_exact (m : Meaning) (s : Slot) (a : Int) (field : Nat) :
    page field + (Value.slotPage s 0).compute m a field + ((Value.slotLow s).compute m a field) % 4096 = m.slot s + a := by
  simp only [Value.compute,page]
  omega

/-- RISC-V: the upper 20 bits, rounded, and a signed lower part add up to the
value. This covers PC-relative, absolute and thread-local pairs. -/
theorem RiscV.pair_exact (v : Int) : (v+0x800)/4096*4096 + signExtend 12 v = v := by
  simp only [signExtend]
  omega

/-- LoongArch: as for AArch64, with a signed low part. -/
theorem LoongArch.pair_exact (m : Meaning) (a : Int) (field : Nat) :
    page field + (Value.pageRelative 0x800).compute m a field + signExtend 12 (Value.pageOffset.compute m a field) =
      m.symbol + a := by
  simp only [Value.compute,page,signExtend]
  omega

/-- PowerPC: a rounded high half and a signed low half. -/
theorem Power.pair_exact (v : Int) : (v+0x8000)/0x10000*0x10000 + signExtend 16 v = v := by
  simp only [signExtend]
  omega

/-- What the third and fourth instruction of LoongArch add affects only the
upper 32 bits, so two instructions with 32 bits of immediates are enough. -/
theorem beyond_high (target code : Int) : beyond target code % 2^32 = 0 := by
  simp only [beyond,page,signExtend]
  omega

/-- The code that replaces a TLS descriptor on AArch64 loads two halves. The
range check of the first makes them enough. -/
theorem AArch64.halves_exact (v : Int) (fits : CoreLink.Patch.Fit.unsigned.within 32 v = true) :
    v/0x10000%0x10000*0x10000 + v%0x10000 = v := by
  simp only [CoreLink.Patch.Fit.within,decide_eq_true_eq] at fits
  omega

/-! ## Alignment padding -/

namespace Tidy

/-- An instruction byte, not one of the padding. -/
def Kept (cs : List (Cut × List Nat)) (i : Nat) : Prop := ∀ x ∈ cs, i+x.2.length < x.1.start ∨ x.1.stop ≤ i

private def lost (cs : List (Cut × List Nat)) (i : Nat) : Nat :=
  match cs with
  | [] => 0
  | (c,_) :: rest => (min i c.stop - min i c.start) + lost rest i

private theorem lost_fold (cs : List (Cut × List Nat)) (i n : Nat) :
    (cs.map (·.1)).foldl (fun n c => n + (min i c.stop - min i c.start)) n = n + lost cs i := by
  induction cs generalizing n with
  | nil => rfl
  | cons x cs ih => rw [List.map_cons,List.foldl_cons,ih]; simp only [lost]; omega

private theorem ordered_le {size from_ : Nat} {cs : List (Cut × List Nat)} (h : Ordered size from_ cs) : from_ ≤ size := by
  induction cs generalizing from_ with
  | nil => exact h
  | cons x cs ih => have := ih h.2.2; have := h.1; have := h.2.1; omega

private theorem lost_early {size from_ : Nat} {cs : List (Cut × List Nat)} (h : Ordered size from_ cs) {i : Nat}
    (le : i ≤ from_) : lost cs i = 0 := by
  induction cs generalizing from_ with
  | nil => rfl
  | cons x cs ih =>
    obtain ⟨a,b,c⟩ := h
    simp only [lost,ih c (by omega)]
    omega

private theorem lost_le {size from_ : Nat} {cs : List (Cut × List Nat)} (h : Ordered size from_ cs) {i : Nat}
    (le : from_ ≤ i) : lost cs i ≤ i-from_ := by
  induction cs generalizing from_ with
  | nil => simp [lost]
  | cons x cs ih =>
    obtain ⟨a,b,c⟩ := h
    simp only [lost]
    by_cases far : x.1.stop ≤ i
    · have := ih c far; omega
    · rw [lost_early c (by omega)]; omega

private theorem get_append (a b : ByteArray) (i : Nat) :
    (a ++ b).data[i]? = if i < a.size then a.data[i]? else b.data[i-a.size]? := by
  rw [ByteArray.data_append,Array.getElem?_append]
  rfl

private theorem get_extract (d : ByteArray) (p q i : Nat) (le : q ≤ d.size) (lt : p+i < q) :
    (d.extract p q).data[i]? = d.data[p+i]? := by
  rw [ByteArray.data_extract,Array.getElem?_extract]
  have : d.data.size = d.size := rfl
  rw [ite_eq_left (by omega)]

private theorem cut_get {data : ByteArray} {cs : List (Cut × List Nat)} {from_ i : Nat} (h : Ordered data.size from_ cs)
    (kept : Kept cs i) (le : from_ ≤ i) (lt : i < data.size) :
    (cutBytes data from_ cs).data[i-from_-lost cs i]? = data.data[i]? := by
  induction cs generalizing from_ with
  | nil =>
    simp only [cutBytes,lost,Nat.sub_zero]
    rw [get_extract _ _ _ _ (Nat.le_refl _) (by omega)]
    congr 1; omega
  | cons x cs ih =>
    obtain ⟨a,b,c⟩ := h
    have top := ordered_le c
    have here : (data.extract from_ (x.1.start-x.2.length)).size = x.1.start-x.2.length-from_ := by
      rw [ByteArray.size_extract]; omega
    have pad : (ByteArray.mk (x.2.map UInt8.ofNat).toArray).size = x.2.length := by simp [ByteArray.size]
    simp only [cutBytes]
    rcases kept x List.mem_cons_self with early | late
    · have none_ := lost_early (i := i) c (by omega)
      simp only [lost,none_]
      rw [get_append,ByteArray.size_append,here,pad,ite_eq_left (by omega),get_append,here,ite_eq_left (by omega),
        get_extract _ _ _ _ (by omega) (by omega)]
      congr 1; omega
    · have bound := lost_le c late
      simp only [lost]
      rw [get_append,ByteArray.size_append,here,pad,ite_eq_right (by omega)]
      rw [← ih c (fun y hy => kept y (List.mem_cons_of_mem _ hy)) late]
      congr 1; omega

/-- Cutting padding keeps every other byte, at the position that symbols and
relocations of that byte move to. -/
theorem cut_exact {data : ByteArray} {cs : List (Cut × List Nat)} {i : Nat} (h : Ordered data.size 0 cs)
    (kept : Kept cs i) (lt : i < data.size) :
    (cutBytes data 0 cs).data[shift (cs.map (·.1)) i]? = data.data[i]? := by
  have := cut_get h kept (Nat.zero_le _) lt
  unfold shift
  rw [lost_fold]
  simpa using this

/-- The end of padding for `align` lies at a multiple of it. -/
theorem need_aligned (at_ align : Nat) (pos : 0 < align) :
    (at_ + ((at_+align-1)/align*align - at_)) % align = 0 := by
  have h := Nat.div_add_mod (at_+align-1) align
  have r := Nat.mod_lt (at_+align-1) pos
  rw [Nat.mul_comm] at h
  rw [show at_ + ((at_+align-1)/align*align - at_) = (at_+align-1)/align*align by omega]
  exact Nat.mul_mod_left _ _

end Tidy
end SystemLink
