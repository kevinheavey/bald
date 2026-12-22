import LinkPicProofs

/-! Model the shift, carry and cursor steps of the RELR bootstrap.
Compare their rebased addresses to the generic ELF decoder. The
byte-level refinement in LinkPicMachineProofs connects these steps
to the program headers and the instructions executed on Linux. -/
namespace LinkReference.Pic.Bootstrap
open Relr Relr.Elf

/-- One right shift per bit, advancing the destination even on a
clear carry. The countdown includes trailing zeros. -/
def bits : Nat → Nat → Nat → List Nat × Nat
  | 0, cursor, _ => ([],cursor)
  | n+1, cursor, word =>
    let (sites,next) := bits n (cursor + 8) (word >>> 1)
    (if word.testBit 0 then cursor :: sites else sites,next)

/-- A direct address is reconstructed from the shifted payload.
The cursor entering the first instruction can have any value. -/
def walk (bias : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | cursor, word :: words =>
    let payload := word >>> 1
    if word.testBit 0 then
      let (sites,next) := bits 63 cursor payload
      sites ++ walk bias next words
    else
      let site := bias + 2*payload
      site :: walk bias (site+8) words

theorem window (n bias cursor word : Nat) :
    bits n (bias+cursor) word =
      ((expand 8 n cursor word).map (bias+·),bias+(cursor+n*8)) := by
  induction n generalizing cursor word with
  | zero => simp [bits,expand]
  | succ n ih =>
    rw [bits,Nat.add_assoc,ih]
    have last : cursor + 8 + n*8 = cursor + (n+1)*8 := by omega
    simp only [Nat.testBit_zero,decide_eq_true_eq,Nat.shiftRight_eq_div_pow,
      Nat.pow_one,last,expand]
    split <;> rfl

theorem walk_load (bias cursor : Nat) (words : List Nat) :
    walk bias (bias+cursor) words = (load 8 cursor words).map (bias+·) := by
  induction words generalizing cursor with
  | nil => rfl
  | cons w ws ih =>
    by_cases even : w % 2 = 0
    · have carry : w.testBit 0 = false := by simp [even]
      have twice : 2*(w >>> 1) = w := by rw [Nat.shiftRight_eq_div_pow,Nat.pow_one]; omega
      simp only [walk,carry,Bool.false_eq_true,ite_false,twice,load,even,ite_true,List.map_cons]
      rw [Nat.add_assoc,ih]
    · have carry : w.testBit 0 = true := by simp only [Nat.testBit_zero,decide_eq_true_eq]; omega
      simp only [walk,carry,ite_true,window,load,even,ite_false,List.map_append,
        Nat.shiftRight_eq_div_pow,Nat.pow_one]
      rw [ih]
      rfl

private theorem initialized {words : List Nat} (valid : readable none words)
    (bias initial : Nat) :
    walk bias initial words = walk bias (bias+0) words := by
  cases words with
  | nil => rfl
  | cons w ws =>
    have even : w % 2 = 0 := by
      by_cases odd : w % 2 = 0
      · exact odd
      simp [readable,odd] at valid
    have carry : w.testBit 0 = false := by simp [even]
    simp only [walk,carry,Bool.false_eq_true,ite_false]

/-- Read the RELR bytes from the actual program headers. Even the
first bitmap has an initialized cursor, independent of the original
%r8. Address arithmetic is observed modulo the machine word. -/
theorem addresses {fs : Manifest} {b : ByteArray} {e : Parsed}
    (verified : verifyRelative fs b) (parsed : Relr.Elf.parse b = .ok e)
    (bias initial : Nat) :
    let data := payload b e.relr
    let words := readWords 8 false (data.length / 8) data
    (walk bias initial words).map (· % 2^64) =
      (packedSites fs).map (fun p => (bias+p) % 2^64) := by
  simp only [verifyRelative,parsed,Bool.and_eq_true,beq_iff_eq] at verified
  obtain ⟨width,cert⟩ := verified
  simp only [certify,width,Bool.and_eq_true] at cert
  have h := cert.1.1.2
  simp at h
  have read := h.2
  rw [incrementalSpec] at read
  split at read
  · rename_i ready
    rw [Option.some.inj read |>.symm]
    simp only [readWire,decode,initialized ready.2 bias initial,walk_load,List.map_map,Function.comp_def]
  · contradiction

end LinkReference.Pic.Bootstrap
