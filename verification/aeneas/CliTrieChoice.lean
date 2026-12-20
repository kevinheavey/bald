import CliTrieEdge

/-! A longest match specification for one vocabulary at a time. A match
records whether a two-byte joined option should be kept intact. Exact and
separate-equals names win ties with joined prefixes. -/
open Aeneas Aeneas.Std
namespace CliTrie

abbrev Masks := Std.U8 × Std.U8

def bit (mask : Std.U8) (k : Nat) : Bool := mask.bv.getLsbD k

def records (m : Masks) (k : Nat) (found : Option Bool) : Prop :=
  bit m.1 k = found.isSome ∧ bit m.2 k = found.getD false

def prefer (old recent : Option Bool) : Option Bool :=
  match recent with
  | none => old
  | some b => some b

def claim (k : Nat) (mask : Std.U8) (short : Bool) : Option Bool :=
  if bit mask k then some short else none

def candidate (k : Nat) (long : Bool) (depth : Nat) (n : Node) (b : Std.U8) : Option Bool :=
  let joined := claim k n.2.2.2.1 (depth == 2)
  if long && b == 61#u8 then prefer joined (claim k n.2.2.2.2.1 false) else joined

/-- Look for a longer name first, falling back to a prefix only when
the rest of the word offers no better match for this vocabulary. -/
def best (ns : List Node) (coff long : Bool) (k i : Nat) (n : Node) (depth : Nat) :
    List Std.U8 → Option Bool
  | [] => claim k n.2.2.1 false
  | b :: bs =>
    let current := candidate k long depth n b
    match edge ns coff i n b with
    | none => current
    | some (j, c) => prefer current (best ns coff long k j c (depth + 1) bs)

def register (m : Masks) (mask : Std.U8) (short : Bool) : Masks :=
  (m.1 ||| mask, if short then m.2 ||| mask else m.2 &&& ~~~mask)

def extend (m : Masks) (long : Bool) (depth : Nat) (n : Node) (b : Std.U8) : Masks :=
  let joined := register m n.2.2.2.1 (depth == 2)
  if long && b == 61#u8 then register joined n.2.2.2.2.1 false else joined

def accumulate (ns : List Node) (coff long : Bool) (i : Nat) (n : Node)
    (m : Masks) (depth : Nat) : List Std.U8 → Masks
  | [] => register m n.2.2.1 false
  | b :: bs =>
    let updated := extend m long depth n b
    match edge ns coff i n b with
    | none => updated
    | some (j, c) => accumulate ns coff long j c updated (depth + 1) bs

theorem prefer_assoc (a b c : Option Bool) :
    prefer (prefer a b) c = prefer a (prefer b c) := by cases c <;> rfl

theorem register_zero (m : Masks) (short : Bool) : register m 0#u8 short = m := by
  rcases m with ⟨⟨a⟩,⟨b⟩⟩
  cases short <;> simp [register]
  exact congrArg (fun bv : BitVec 8 => (⟨bv⟩ : Std.U8)) (BitVec.and_allOnes (x := b))

theorem records.registered {m : Masks} {k : Nat} {old : Option Bool} (h : records m k old)
    (mask : Std.U8) (short : Bool) :
    records (register m mask short) k (prefer old (claim k mask short)) := by
  rcases h with ⟨a, b⟩
  unfold bit at a b
  cases short <;> cases hbit : mask.bv.getLsbD k <;>
    simp [records, register, prefer, claim, bit, a, b, hbit]
  intro h
  by_contra! ge
  rw [BitVec.getLsbD_of_ge _ _ ge, h] at b
  contradiction

theorem records.extended {m : Masks} {k : Nat} {old : Option Bool} (h : records m k old)
    (long : Bool) (depth : Nat) (n : Node) (b : Std.U8) :
    records (extend m long depth n b) k (prefer old (candidate k long depth n b)) := by
  have j := h.registered n.2.2.2.1 (depth == 2)
  simp only [extend, candidate]
  split
  · rw [← prefer_assoc]
    exact j.registered _ _
  · exact j

theorem longest (ns : List Node) (coff long : Bool) (i : Nat) (n : Node)
    (m : Masks) (depth : Nat) (bs : List Std.U8) {k : Nat} {old : Option Bool} (h : records m k old) :
    records (accumulate ns coff long i n m depth bs) k (prefer old (best ns coff long k i n depth bs)) := by
  induction bs generalizing i n m depth old with
  | nil => exact h.registered _ _
  | cons b bs ih =>
    have e := h.extended long depth n b
    simp only [accumulate, best]
    split
    · exact e
    · rw [← prefer_assoc]
      exact ih _ _ _ _ e

end CliTrie
