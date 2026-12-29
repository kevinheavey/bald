import PeLinkStages
import PeLinkRelocProofs
import PeLinkStored
import PeLinkTablesMemory

/-! What the short pieces of code that a linker adds do: a jump through the slot of an import (`Output.through`). A proof about a linker says which bytes
it writes, and this says what the claim about PE links makes of them. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link PeLink.Reloc Relr
open PeLink.Tables (leBytes)

/-- A section of the file stores `l` as code at address `a`. -/
structure Coded (x : Output) (a : Nat) (l : List UInt8) : Prop where
  stored : ∃ r ∈ x.view.regions.toList, r.execute = true ∧ r.address ≤ a ∧ a+l.length ≤ r.address+min r.size r.stored ∧
    ∀ (i : Nat) (b : UInt8), l[i]? = some b → Elf.bytes x.bytes (r.offset+(a-r.address)+i) = b.toNat

private theorem read_of {f : Nat → Nat} : ∀ {l : List UInt8} {p : Nat}, (∀ (i : Nat) (b : UInt8), l[i]? = some b → f (p+i) = b.toNat) →
    Store.read f p l.length = l.map UInt8.toNat
  | [], _, _ => rfl
  | b :: l, p, h => by
    have first := h 0 b rfl
    have rest := read_of (f := f) (l := l) (p := p+1) fun i c at_ => by
      have := h (i+1) c (by simpa using at_)
      rwa [show p+1+i = p+(i+1) by omega]
    simp only [List.length_cons,Store.read,List.range_succ_eq_map,List.map_cons,List.map_map] at rest ⊢
    refine List.cons_eq_cons.mpr ⟨by simpa using first,?_⟩
    rw [← rest]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    congr 1; omega

private theorem value_le : ∀ (n w : Nat), w < 256^n → value ((leBytes n w).map UInt8.toNat) = w
  | 0, w, h => by simp at h; subst h; rfl
  | n+1, w, h => by
    have : w/256 < 256^n := by rw [Nat.pow_succ] at h; omega
    simp only [leBytes,List.map_cons,value,value_le n _ this]
    simp
    omega

namespace Coded
variable {x : Output} {a : Nat} {l : List UInt8}

/-- A part of the code. -/
theorem part {p q r : List UInt8} (h : Coded x a (p ++ q ++ r)) : Coded x (a+p.length) q := by
  obtain ⟨g,mem,run,low,high,bytes⟩ := h
  simp only [List.length_append] at high
  refine ⟨g,mem,run,by omega,by omega,fun i b at_ => ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have := bytes (p.length+i) b (by rw [List.append_assoc,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)]; simpa using at_)
  rw [← this]
  congr 1; omega

theorem runs (h : Coded x a l) (sound : Sound x.bytes x.view) (some_ : 0 < l.length) : x.runs a l.length = true := by
  obtain ⟨g,mem,run,low,high,_⟩ := h
  unfold Output.runs Output.mapped
  rw [region_only sound mem some_ low (by omega)]
  simpa using run

/-- The number that the code has there. -/
theorem number {n w : Nat} (h : Coded x a (leBytes n w)) (sound : Sound x.bytes x.view) (some_ : 0 < n) (small : w < 256^n) : x.number? a n = some w := by
  obtain ⟨g,mem,_,low,high,bytes⟩ := h
  rw [PeLink.Tables.leBytes_length] at high
  unfold Output.number? Output.mapped
  rw [region_only sound mem some_ low (by omega)]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (by omega)]
  unfold Elf.number
  have := read_of bytes
  rw [PeLink.Tables.leBytes_length] at this
  rw [this,value_le n w small]

end Coded

/-- A field of four bytes that counts from its end leads to `t`. -/
theorem Coded.follow {x : Output} {a w t : Nat} (h : Coded x a (leBytes 4 w)) (sound : Sound x.bytes x.view) (small : w < 2^32)
    (leads : extend 32 w = (t : Int)-(a+4)) : x.follow a = some t := by
  unfold Output.follow
  rw [h.number sound (by omega) small]
  simp only [Option.bind_eq_bind,Option.bind_some,leads]
  rw [ite_eq_left (by omega)]
  congr 1; omega

private theorem jumps {x : Output} {a w : Nat} (h : Coded x a ([0xff,0x25] ++ leBytes 4 w)) (sound : Sound x.bytes x.view) :
    x.code a [some 0xff,some 0x25,none,none,none,none] = true ∧ Coded x (a+2) (leBytes 4 w) := by
  have one : Coded x a (leBytes 1 0xff) := h.part (p := []) (q := [0xff]) (r := 0x25 :: leBytes 4 w)
  have two : Coded x (a+1) (leBytes 1 0x25) := h.part (p := [0xff]) (q := [0x25]) (r := leBytes 4 w)
  have three := Coded.part (p := [0xff,0x25]) (q := leBytes 4 w) (r := []) (by simpa using h)
  refine ⟨?_,three⟩
  have run := h.runs sound (by simp)
  have a1 := one.number sound (by omega) (by omega)
  have a2 := two.number sound (by omega) (by omega)
  simp only [List.length_append,List.length_cons,List.length_nil,PeLink.Tables.leBytes_length] at run
  unfold Output.code
  simp [List.zipIdx,run,a1,a2]

/-- `jmp [slot]` on x64, whose field counts from its end. -/
theorem through_x64 {x : Output} {a w slot : Nat} (sound : Sound x.bytes x.view) (machine : x.view.machine = .x64) (h : Coded x a ([0xff,0x25] ++ leBytes 4 w))
    (small : w < 2^32) (leads : extend 32 w = (slot : Int)-(a+6)) : x.through a = some slot := by
  obtain ⟨code,field⟩ := jumps h sound
  unfold Output.through
  rw [machine]
  simp only [code,ite_true]
  exact field.follow sound small (by rw [leads]; omega)

/-- `jmp [slot]` on i386, whose field is an address that moves with the image. -/
theorem through_i386 {x : Output} {a slot : Nat} (sound : Sound x.bytes x.view) (machine : x.view.machine = .i386)
    (h : Coded x a ([0xff,0x25] ++ leBytes 4 (x.view.base+slot))) (small : x.view.base+slot < 2^32)
    (moves : x.view.fixed = true ∨ x.relocations.contains (a+2) = true) : x.through a = some slot := by
  obtain ⟨code,field⟩ := jumps h sound
  have number := field.number sound (by omega) small
  unfold Output.through
  rw [machine]
  simp only [code,ite_true,number,Option.bind_eq_bind,Option.bind_some,Nat.add_sub_cancel_left]
  rw [ite_eq_left]
  exact ⟨by omega,by rw [machine]; exact number,moves⟩

/-- `adrp x16; ldr x16, [x16]; br x16` on ARM64. The first counts pages and the second has the rest. -/
theorem through_arm64 {x : Output} {a u v slot : Nat} (sound : Sound x.bytes x.view) (machine : x.view.machine = .arm64)
    (h : Coded x a (leBytes 4 u ++ leBytes 4 v ++ leBytes 4 0xd61f0200)) (small : u < 2^32 ∧ v < 2^32) (page : x.view.base%4096 = 0)
    (first : u &&& 0x9f00001f = 0x90000010) (second : v &&& 0xffc003ff = 0xf9400210)
    (leads : Reloc.Field.read .adr u = ((slot/4096 : Nat) : Int)-((a/4096 : Nat) : Int)) (rest : Reloc.Field.read .access v = ((slot%4096 : Nat) : Int)) :
    x.through a = some slot := by
  have one := (Coded.part (p := []) (q := leBytes 4 u) (r := leBytes 4 v ++ leBytes 4 0xd61f0200) (by simpa using h)).number sound (by omega) small.1
  have two := (Coded.part (p := leBytes 4 u) (q := leBytes 4 v) (r := leBytes 4 0xd61f0200) h).number sound (by omega) small.2
  have three := (Coded.part (p := leBytes 4 u ++ leBytes 4 v) (q := leBytes 4 0xd61f0200) (r := []) (by simpa using h)).number sound (by omega) (by omega)
  have run := h.runs sound (by simp)
  simp only [List.length_append,List.length_nil,PeLink.Tables.leBytes_length,Nat.add_zero,Nat.reduceAdd] at one two three run
  unfold Output.through
  rw [machine]
  simp only [run,Output.instruction,one,two,three,first,second,Option.map_some,Output.pair,leads,rest,Option.bind_eq_bind,Option.bind_some]
  simp
  omega

/-! ## Code that loads a DLL

The first contents of a delayed slot point to a short piece of code. This takes the address of the slot and goes to the resolver of the DLL, which calls the
helper with the row of the DLL. -/

/-- The bytes are as the pattern says, where it says something. -/
def fits : List (Option Nat) → List UInt8 → Bool
  | none :: ps, _ :: bs => fits ps bs
  | some c :: ps, b :: bs => b.toNat == c && fits ps bs
  | [], [] => true
  | _, _ => false

private theorem fits_at : ∀ {ps : List (Option Nat)} {bs : List UInt8}, fits ps bs = true → bs.length = ps.length ∧
    ∀ (i c : Nat), ps[i]? = some (some c) → ∃ b, bs[i]? = some b ∧ b.toNat = c
  | [], [], _ => ⟨rfl,by simp⟩
  | none :: ps, _ :: bs, h => by
    obtain ⟨len,each⟩ := fits_at (ps := ps) (bs := bs) h
    refine ⟨by simp [len],fun i c at_ => ?_⟩
    cases i with
    | zero => simp at at_
    | succ i => simpa using each i c (by simpa using at_)
  | some d :: ps, b :: bs, h => by
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨len,each⟩ := fits_at (ps := ps) (bs := bs) h.2
    refine ⟨by simp [len],fun i c at_ => ?_⟩
    cases i with
    | zero => exact ⟨b,rfl,by simpa [h.1] using at_⟩
    | succ i => simpa using each i c (by simpa using at_)

namespace Coded
variable {x : Output} {a : Nat} {l : List UInt8}

theorem field (h : Coded x a l) (k n : Nat) {q : List UInt8} (is : (l.drop k).take n = q) (inside : k ≤ l.length) : Coded x (a+k) q := by
  have whole : l = l.take k ++ q ++ l.drop (k+n) := by
    rw [← is,List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]
  rw [whole] at h
  have := h.part
  rwa [List.length_take,Nat.min_eq_left inside] at this

/-- Code that looks like this. -/
theorem code {ps : List (Option Nat)} (h : Coded x a l) (sound : Sound x.bytes x.view) (some_ : ps ≠ []) (like : fits ps l = true) : x.code a ps = true := by
  obtain ⟨len,each⟩ := fits_at like
  have pos : 0 < ps.length := List.length_pos_iff.mpr some_
  unfold Output.code
  rw [Bool.and_eq_true]
  refine ⟨by rw [← len]; exact h.runs sound (by omega),List.all_eq_true.mpr ?_⟩
  rintro ⟨c,i⟩ mem
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  dsimp only at at_ ⊢
  cases c with
  | none => rfl
  | some c =>
    obtain ⟨b,here,is⟩ := each i c at_
    have small := (List.getElem?_eq_some_iff.mp here).1
    have one : Coded x (a+i) (leBytes 1 b.toNat) := by
      refine h.field i 1 ?_ (by omega)
      rw [List.drop_eq_getElem_cons small]
      simp [leBytes,(List.getElem?_eq_some_iff.mp here).2]
    have := one.number sound (by omega) (by have := b.toNat_lt; omega)
    simp [this,is]

end Coded

/-- **A delayed slot on x64 loads its DLL.** `lea rax, [slot]; jmp resolver`, and the resolver has the row and the helper. -/
theorem late_x64 {x : Output} {slot a t row helper u v p q : Nat} {l : List UInt8} (sound : Sound x.bytes x.view) (machine : x.view.machine = .x64)
    (first : x.Points slot a) (h : Coded x a ([0x48,0x8d,0x05] ++ leBytes 4 u ++ [0xe9] ++ leBytes 4 v)) (code : Coded x t l)
    (like : fits (resolver .x64).1 l = true) (rows : (l.drop 54).take 4 = leBytes 4 p) (calls : (l.drop 59).take 4 = leBytes 4 q)
    (small : u < 2^32 ∧ v < 2^32 ∧ p < 2^32 ∧ q < 2^32) (to_slot : extend 32 u = (slot : Int)-(a+7)) (to_resolver : extend 32 v = (t : Int)-(a+12))
    (to_row : extend 32 p = (row : Int)-(t+58)) (to_helper : extend 32 q = (helper : Int)-(t+63)) : x.late slot = some (row,helper) := by
  have len : l.length = 119 := (fits_at like).1.trans rfl
  have one := (h.field 3 4 (q := leBytes 4 u) (by rfl) (by simp)).follow sound small.1 (t := slot) (by rw [to_slot]; omega)
  have two := (h.field 8 4 (q := leBytes 4 v) (by rfl) (by simp)).follow sound small.2.1 (t := t) (by rw [to_resolver]; omega)
  have three := (code.field 54 4 rows (by omega)).follow sound small.2.2.1 (t := row) (by rw [to_row]; omega)
  have four := (code.field 59 4 calls (by omega)).follow sound small.2.2.2 (t := helper) (by rw [to_helper]; omega)
  have short := h.code sound (ps := [some 0x48,some 0x8d,some 0x05,none,none,none,none,some 0xe9,none,none,none,none]) (by simp) (by rfl)
  have long := code.code sound (by simp [resolver]) like
  have number : x.number? slot Machine.x64.width = some (x.view.base+a) := by have := first.1; rwa [machine] at this
  unfold Output.late
  simp only [machine]
  rw [show (resolver .x64) = ((resolver .x64).1,54,59) from rfl]
  simp [number,first,short,Output.operand,machine,one,two,long,three,four]

/-- An address in the code of i386, which moves with the image. -/
private theorem Coded.absolute {x : Output} {a t : Nat} (sound : Sound x.bytes x.view) (machine : x.view.machine = .i386)
    (h : Coded x a (leBytes 4 (x.view.base+t))) (small : x.view.base+t < 2^32) (moves : x.view.fixed = true ∨ x.relocations.contains a = true) :
    x.operand a = some t := by
  have number := h.number sound (by omega) small
  have points : x.Points a t := ⟨by rw [machine]; exact number,moves⟩
  unfold Output.operand
  simp [machine,number,points]

/-- **A delayed slot on i386 loads its DLL.** `mov eax, slot; jmp resolver`. -/
theorem late_i386 {x : Output} {slot a t row helper v q : Nat} {l : List UInt8} (sound : Sound x.bytes x.view) (machine : x.view.machine = .i386)
    (first : x.Points slot a) (h : Coded x a ([0xb8] ++ leBytes 4 (x.view.base+slot) ++ [0xe9] ++ leBytes 4 v)) (code : Coded x t l)
    (like : fits (resolver .i386).1 l = true) (rows : (l.drop 4).take 4 = leBytes 4 (x.view.base+row)) (calls : (l.drop 9).take 4 = leBytes 4 q)
    (small : x.view.base+slot < 2^32 ∧ v < 2^32 ∧ x.view.base+row < 2^32 ∧ q < 2^32)
    (moves : x.view.fixed = true ∨ x.relocations.contains (a+1) = true ∧ x.relocations.contains (t+4) = true) (to_resolver : extend 32 v = (t : Int)-(a+10))
    (to_helper : extend 32 q = (helper : Int)-(t+13)) : x.late slot = some (row,helper) := by
  have len : l.length = 17 := (fits_at like).1.trans rfl
  have one := (h.field 1 4 (q := leBytes 4 (x.view.base+slot)) (by rfl) (by simp)).absolute sound machine small.1 (moves.imp id (·.1))
  have two := (h.field 6 4 (q := leBytes 4 v) (by rfl) (by simp)).follow sound small.2.1 (t := t) (by rw [to_resolver]; omega)
  have three := (code.field 4 4 rows (by omega)).absolute sound machine small.2.2.1 (moves.imp id (·.2))
  have four := (code.field 9 4 calls (by omega)).follow sound small.2.2.2 (t := helper) (by rw [to_helper]; omega)
  have short := h.code sound (ps := [some 0xb8,none,none,none,none,some 0xe9,none,none,none,none]) (by simp) (by rfl)
  have long := code.code sound (by simp [resolver]) like
  have number : x.number? slot Machine.i386.width = some (x.view.base+a) := by have := first.1; rwa [machine] at this
  unfold Output.late
  simp only [machine]
  rw [show (resolver .i386) = ((resolver .i386).1,4,9) from rfl]
  simp [number,first,short,one,two,long,three,four]

/-- Two instructions that take an address: its page and the rest. -/
theorem Coded.pair {x : Output} {a u v t : Nat} {second : Reloc.Field} (sound : Sound x.bytes x.view) (h : Coded x a (leBytes 4 u ++ leBytes 4 v))
    (small : u < 2^32 ∧ v < 2^32) (page : x.view.base%4096 = 0) (leads : Reloc.Field.read .adr u = ((t/4096 : Nat) : Int)-((a/4096 : Nat) : Int))
    (rest : second.read v = ((t%4096 : Nat) : Int)) : x.number? a 4 = some u ∧ x.number? (a+4) 4 = some v ∧ x.pair a second = some t := by
  have one := (Coded.part (p := []) (q := leBytes 4 u) (r := leBytes 4 v) (by simpa using h)).number sound (by omega) small.1
  have two := (Coded.part (p := leBytes 4 u) (q := leBytes 4 v) (r := []) (by simpa using h)).number sound (by omega) small.2
  simp only [List.length_nil,PeLink.Tables.leBytes_length,Nat.add_zero] at one two
  refine ⟨one,two,?_⟩
  unfold Output.pair
  simp only [one,two,leads,rest,Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (by omega)]
  congr 1; omega

/-- **A delayed slot on ARM64 loads its DLL.** `adrp x17, slot; add x17, x17, slot; b resolver`. -/
theorem late_arm64 {x : Output} {slot a t row helper u1 u2 v p1 p2 q1 q2 : Nat} {l : List UInt8} (sound : Sound x.bytes x.view) (machine : x.view.machine = .arm64)
    (page : x.view.base%4096 = 0) (first : x.Points slot a) (h : Coded x a (leBytes 4 u1 ++ leBytes 4 u2 ++ leBytes 4 v)) (code : Coded x t l)
    (like : fits (resolver .arm64).1 l = true) (rows : (l.drop 48).take 8 = leBytes 4 p1 ++ leBytes 4 p2) (calls : (l.drop 56).take 8 = leBytes 4 q1 ++ leBytes 4 q2)
    (small : (u1 < 2^32 ∧ u2 < 2^32 ∧ v < 2^32) ∧ (p1 < 2^32 ∧ p2 < 2^32) ∧ q1 < 2^32 ∧ q2 < 2^32)
    (words : (u1 &&& 0x9f00001f = 0x90000011 ∧ u2 &&& 0xffc003ff = 0x91000231 ∧ v &&& 0xfc000000 = 0x14000000) ∧
      (p1 &&& 0x9f00001f = 0x90000000 ∧ p2 &&& 0xffc003ff = 0x91000000) ∧ q1 &&& 0x9f00001f = 0x90000002 ∧ q2 &&& 0xffc003ff = 0x91000042)
    (to_slot : Reloc.Field.read .adr u1 = ((slot/4096 : Nat) : Int)-((a/4096 : Nat) : Int) ∧ Reloc.Field.read .add u2 = ((slot%4096 : Nat) : Int))
    (to_resolver : Reloc.Field.read .branch26 v = (t : Int)-(a+8))
    (to_row : Reloc.Field.read .adr p1 = ((row/4096 : Nat) : Int)-(((t+48)/4096 : Nat) : Int) ∧ Reloc.Field.read .add p2 = ((row%4096 : Nat) : Int))
    (to_helper : Reloc.Field.read .adr q1 = ((helper/4096 : Nat) : Int)-(((t+56)/4096 : Nat) : Int) ∧ Reloc.Field.read .add q2 = ((helper%4096 : Nat) : Int)) :
    x.late slot = some (row,helper) := by
  have len : l.length = 116 := (fits_at like).1.trans rfl
  obtain ⟨a1,a2,one⟩ := Coded.pair (second := .add) sound (h.field 0 8 (q := leBytes 4 u1 ++ leBytes 4 u2) (by rfl) (by simp)) ⟨small.1.1,small.1.2.1⟩ page
    to_slot.1 to_slot.2
  have branch := h.field 8 4 (q := leBytes 4 v) (by rfl) (by simp)
  have run := branch.runs sound (by simp)
  have jump := branch.number sound (by omega) small.1.2.2
  have whole := h.runs sound (by simp)
  simp only [List.length_append,PeLink.Tables.leBytes_length,Nat.reduceAdd] at run whole
  have two : x.hop (a+8) = some t := by
    unfold Output.hop
    simp only [machine,run,Output.instruction,jump,Option.map_some,words.1.2.2,to_resolver,Option.bind_eq_bind,Option.bind_some,Bool.not_true,Bool.false_eq_true,ite_false]
    rw [ite_eq_left (by omega)]
    congr 1; omega
  obtain ⟨b1,b2,three⟩ := Coded.pair (second := .add) sound (code.field 48 8 rows (by omega)) small.2.1 page to_row.1 to_row.2
  obtain ⟨c1,c2,four⟩ := Coded.pair (second := .add) sound (code.field 56 8 calls (by omega)) small.2.2 page to_helper.1 to_helper.2
  have long := code.code sound (by simp [resolver]) like
  have number : x.number? slot Machine.arm64.width = some (x.view.base+a) := by have := first.1; rwa [machine] at this
  simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at a1 a2 one b1 b2 c1 c2
  unfold Output.late
  simp only [machine]
  rw [show (resolver .arm64) = ((resolver .arm64).1,48,56) from rfl]
  simp [number,first,whole,Output.instruction,a1,a2,words,Output.operand,machine,one,two,long,b1,b2,c1,c2,three,four]

#print axioms late_i386
#print axioms late_arm64
#print axioms late_x64
#print axioms through_x64
#print axioms through_i386
#print axioms through_arm64
end PeLink.Meaning
