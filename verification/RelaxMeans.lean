import FieldMeans

/-! Instructions that a linker changes so that they do without the word in the GOT, for the claim about whole links (`Case.field`): a load becomes the address itself, a call or a jump
goes to the function, and an operand becomes a number. -/
namespace RelaxMeans
open SystemLink SystemLink.Meaning FieldMeans
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {fit : Fit}

/-- The rule of all relocations whose field leads to a word of the GOT with an address. -/
abbrev rule (fit : Fit) : Rule := .whole (.slotRelative .address) 4 fit

/-- The byte of the input that lies `n` before the field, and the one of the file. -/
def Was (d : Contribution) (r : Reloc) (n v : Nat) : Prop := Relr.Elf.bytes d.data (r.offset-n) = v
def Is (c : Case) (base : Nat) (r : Reloc) (n v : Nat) : Prop := c.number (base+r.offset-n) 1 = some v

/-- An instruction that loads from an address relative to itself, `mov` for `op` 0x8b. -/
structure Loads (d : Contribution) (r : Reloc) (op operand : Nat) : Prop where
  far : 2 ≤ r.offset
  addend : r.addend = -4
  was : Was d r 2 op ∧ Was d r 1 operand
  form : operand%64/8*8+5 = operand

/-- **A load becomes `lea`.** In a file that can move, the name has to have an address that moves too. -/
theorem lea {y : Int} {m : Nat} (code : r.code = 9 ∨ r.code = 41 ∨ r.code = 42 ∨ r.code = 43) (loads : Loads d r 0x8b m) (now : Is c base r 2 0x8d ∧ Is c base r 1 m)
    (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31) (holds : Holds c (base+r.offset) 4 y)
    (moves : c.immobile (c.link.key file r.symbol) = false) (ok : c.stands (c.link.key file r.symbol) S 0 true = true) :
    c.field base file d r (rule fit) = some (r.offset-2,6) := by
  have back := target_back small same
  have read := signed_back (w := 4) (by omega) (x := y) low high
  obtain ⟨far,addend,⟨w2,w1⟩,form⟩ := loads
  obtain ⟨n2,n1⟩ := now
  unfold Was at w2 w1
  unfold Is at n2 n1
  unfold Case.field
  simp only [rule,Rule.whole,holds.number,holds.still,bind,Option.bind_some,read,back,Bool.true_and,w2,w1,n2,n1,Option.getD_some,form,moves,Bool.not_false,ok]
  rcases code with h | h | h | h <;> simp [h,addend,far]

/-- **A call through the word becomes a direct one**, behind a prefix that fills the place. -/
theorem call {y : Int} (code : r.code = 9 ∨ r.code = 41) (far : 2 ≤ r.offset) (addend : r.addend = -4) (was : Was d r 2 0xff ∧ Was d r 1 0x15) (now : Is c base r 2 0x67 ∧ Is c base r 1 0xe8)
    (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31) (holds : Holds c (base+r.offset) 4 y)
    (ok : c.reaches (c.link.key file r.symbol) S = true) : c.field base file d r (rule fit) = some (r.offset-2,6) := by
  have back := target_back small same
  have read := signed_back (w := 4) (by omega) (x := y) low high
  obtain ⟨w2,w1⟩ := was
  obtain ⟨n2,n1⟩ := now
  unfold Was at w2 w1
  unfold Is at n2 n1
  unfold Case.field
  simp only [rule,Rule.whole,holds.number,holds.still,bind,Option.bind_some,read,back,Bool.true_and,w2,w1,n2,n1,Option.getD_some,ok]
  rcases code with h | h <;> simp [h,addend,far]

/-- **A jump through the word becomes a direct one.** Its distance starts a byte earlier, and a `nop` follows. -/
theorem jump {n : Nat} (code : r.code = 9 ∨ r.code = 41) (far : 2 ≤ r.offset) (addend : r.addend = -4) (was : Was d r 2 0xff ∧ Was d r 1 0x25) (now : Is c base r 2 0xe9)
    (nop : c.has (base+r.offset+3) [0x90] = true) (there : c.number (base+r.offset) 4 = some n) (still : c.file.still (base+r.offset-2) 6 = true)
    (to : c.leads (base+r.offset-1) = some S) (ok : c.reaches (c.link.key file r.symbol) S = true) : c.field base file d r (rule fit) = some (r.offset-2,6) := by
  obtain ⟨w2,w1⟩ := was
  unfold Was at w2 w1
  unfold Is at now
  unfold Case.field
  simp only [rule,Rule.whole,there,bind,Option.bind_some,w2,w1,now,Option.getD_some,nop,still,to,Option.any_some,ok]
  rcases code with h | h <;> simp [h,addend,far]

/-- The register of an operand. -/
def register (operand : Nat) : Nat := operand/8%8

/-- The operation with a number instead of a word in memory: its byte and the one that has the register. -/
def immediate (op operand : Nat) : Option (Nat × Nat) := match op with
  | 0x8b => some (0xc7,0xc0+register operand)
  | 0x85 => some (0xf7,0xc0+register operand)
  | op => if op % 8 == 3 && op < 0x40 then some (0x81,0xc0+op+register operand-3) else none

/-- What the prefix becomes, since the register moves to another field. It is REX for 42 and the second byte of REX2 for 43. -/
def moved (code old : Nat) : Nat := if code == 42 then old/8*8+old/4%2 else old/8%2*8+old/64%2*16+old/4%2

/-- The number that an operation gets from its field. One on 64 bits extends the sign. For one on 32 bits, the field can also have an address from 2 GiB to 4 GiB. -/
def Short (code p : Nat) (y : Int) : Prop := -2^31 ≤ y ∧ y < 2^31 ∨ (code = 41 ∨ p/8%2 = 0) ∧ 0 ≤ y ∧ y < 2^32

/-- **An operand becomes the address as a number**, which the loader can't change: the file is not moved, or the address is a number. -/
theorem number {y : Int} {op m op' m' p : Nat} (code : r.code = 41 ∨ (r.code = 42 ∨ r.code = 43) ∧ 3 ≤ r.offset ∧ Was d r 3 p ∧ Is c base r 3 (moved r.code p)) (loads : Loads d r op m)
    (form : immediate op m = some (op',m')) (now : Is c base r 2 op' ∧ Is c base r 1 m') (same : y % 2^64 = S) (range : Short r.code p y)
    (holds : Holds c (base+r.offset) 4 y) (stays : c.view.kind = 2 ∨ c.immobile (c.link.key file r.symbol) = true)
    (ok : c.stands (c.link.key file r.symbol) S 0 true = true) : c.field base file d r (rule fit) = some (if r.code = 41 then (r.offset-2,6) else (r.offset-3,7)) := by
  obtain ⟨far,addend,⟨w2,w1⟩,load⟩ := loads
  obtain ⟨n2,n1⟩ := now
  unfold Was at w2 w1
  unfold Is at n2 n1
  have ops : (op' == 0x8d) = false ∧ (op == 0xff) = false := by
    unfold immediate at form
    split at form
    · cases form; decide
    · cases form; decide
    · split at form
      · rename_i t
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
        cases form
        exact ⟨rfl,by simp; omega⟩
      · cases form
  have named : op = 0x8b ∧ op' = 0xc7 ∧ m' = 0xc0+m/8%8 ∨ op = 0x85 ∧ op' = 0xf7 ∧ m' = 0xc0+m/8%8 ∨
      op ≠ 0x8b ∧ op ≠ 0x85 ∧ op % 8 = 3 ∧ op < 0x40 ∧ op' = 0x81 ∧ m' = 0xc0+op+m/8%8-3 := by
    unfold immediate register at form
    split at form
    · cases form; exact .inl ⟨rfl,rfl,rfl⟩
    · cases form; exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    · split at form
      · rename_i no no' t
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
        cases form
        exact .inr (.inr ⟨no,no',t.1,t.2,rfl,rfl⟩)
      · cases form
  have stays : (c.view.kind == 2 || c.immobile (c.link.key file r.symbol)) = true := by rcases stays with h | h <;> simp [h]
  have long : (r.code != 41 && Relr.Elf.bytes d.data (r.offset-3)/8%2 == 1) = true → -2^31 ≤ y ∧ y < 2^31 := by
    intro is
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at is
    rcases range with small | ⟨which,_⟩
    · exact small
    · rcases code with e | ⟨_,_,was,_⟩
      · exact absurd e is.1
      · unfold Was at was; rw [was] at is; omega
  have ok : (c.stands (c.link.key file r.symbol) (Case.signed 4 (CoreLink.Patch.word 4 y) % 2^64).toNat 0 true ||
      !(r.code != 41 && Relr.Elf.bytes d.data (r.offset-3)/8%2 == 1) && c.stands (c.link.key file r.symbol) (CoreLink.Patch.word 4 y) 0 true) = true := by
    by_cases small : -2^31 ≤ y ∧ y < 2^31
    · have back : (y % 2^64).toNat = S := by omega
      rw [signed_back (w := 4) (x := y) (by omega) small.1 small.2,back,ok]; rfl
    · have wide := range.resolve_left small
      rw [Bool.eq_false_iff.mpr (fun is => small (long is)),show CoreLink.Patch.word 4 y = S by unfold CoreLink.Patch.word; omega,ok]; simp
  unfold Case.field
  simp only [rule,Rule.whole,holds.number,holds.still,bind,Option.bind_some,Bool.true_and,w2,w1,n2,n1,Option.getD_some,ops,stays,ok,Bool.and_false,Bool.false_and,Bool.false_eq_true,
    ite_false,load,addend]
  rcases code with h | ⟨h | h,far',w3,n3⟩
  · rcases named with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨_,_,e,l,rfl,rfl⟩
    · simp [h,far]
    · simp [h,far]
    · simp [h,far,e,l]
  all_goals
    unfold Was at w3
    unfold Is moved at n3
    simp only [h,Nat.reduceBEq,Bool.false_eq_true,ite_true,ite_false] at n3
    rcases named with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨_,_,e,l,rfl,rfl⟩
    · simp [h,far,far',w3,n3]
    · simp [h,far,far',w3,n3]
    · simp [h,far,far',w3,n3,e,l]

#print axioms lea
#print axioms call
#print axioms jump
#print axioms number
end RelaxMeans
