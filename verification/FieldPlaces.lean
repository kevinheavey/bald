import FieldMeans

/-! The addresses that a layout gives to the symbols are ones that the claim accepts, for every kind of field. This is about any linker: `Here` is what the layout says about a symbol, and
`FieldMeans.Meant` what a field needs. -/
open SystemLink SystemLink.Meaning
namespace FieldPlaces
variable {c : Case} {k : Key} {S : Nat}

/-- The symbol is at `S` in this file. Its section has a place and isn't merged, or the symbol is a number. Neither the loader nor a resolver has a say. -/
inductive Here (c : Case) (k : Key) : Nat → Prop
  | inside {g n off b} (own : c.dynamic k = false) (plain : c.indirect k = false) (at_ : c.place k = .inside g n off) (whole : Case.mergeable c.link.source.files[g]!.sections[n]! = false)
      (home : c.places.base[((g,n) : Section)]? = some b) : Here c k (b+off)
  | number {a} (own : c.dynamic k = false) (at_ : c.place k = .absolute a) (fixed : c.view.kind = 2) : Here c k a

/-- Everybody finds the symbol there. -/
theorem Here.stands (h : Here c k S) (addend : Int) (seen : Bool) : c.stands k S addend seen = true := by
  cases h with
  | inside own plain at_ whole home =>
    unfold Case.stands Case.home
    simp [at_,own,plain,whole,home]
  | number _ at_ _ => unfold Case.stands; simp [at_]

/-- The address moves with the file, or the file never moves. -/
theorem Here.moves (h : Here c k S) : c.immobile k = false := by
  cases h with
  | inside _ _ at_ => unfold Case.immobile; simp [at_]
  | number _ _ fixed => unfold Case.immobile; simp [fixed]

/-- A call gets there, too. -/
theorem Here.reached (h : Here c k S) (addend : Int) : c.reaches k S addend = true := by
  have stands := h.stands addend false
  have moves := h.moves
  unfold Case.reaches
  cases h with
  | inside own _ at_ => simp [own,at_,stands,moves]
  | number own at_ => simp [own,at_,stands,moves]

/-- The fields that an address of the symbol settles by itself: not a word of 8 bytes, which the loader may fill, and no use of the GOT. -/
def direct (rule : Rule) (fixed : Bool) : Bool := match rule.value with
  | .address => rule.width != 8 && fixed
  | .relative | .branch | .fromTable | .branchFromTable => true
  | _ => false

variable {base file : Nat} {d : Contribution} {r : Reloc} {m : SystemLink.Meaning} {rule : Rule}

/-- **An address from the layout is right for each such field.** -/
theorem meant (h : Here c (c.link.key file r.symbol) S) (kind : direct rule (c.view.kind == 2) = true) (small : S < 2^64) (symbol : m.symbol = S) (branch : m.branch = S)
    (table : rule.value = .fromTable ∨ rule.value = .branchFromTable → c.table = some m.table) : FieldMeans.Meant c base file d r m rule := by
  unfold direct at kind
  unfold FieldMeans.Meant
  split at kind
  · rename_i value
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at kind
    simp only [value,kind.1,ite_false]
    exact ⟨by rw [symbol]; exact small,.inl kind.2,by rw [symbol]; exact h.stands _ _⟩
  · rename_i value
    simp only [value]
    refine ⟨by rw [symbol]; exact small,?_⟩
    unfold FieldMeans.Reaches
    rw [symbol]
    split
    · exact h.reached 0
    · exact ⟨h.moves,h.stands _ _⟩
  · rename_i value
    simp only [value]
    exact ⟨by rw [branch]; exact small,by rw [branch]; exact h.reached _⟩
  · rename_i value
    simp only [value]
    exact ⟨by rw [symbol]; exact small,table (.inl value),h.moves,by rw [symbol]; exact h.stands _ _⟩
  · rename_i value
    simp only [value]
    exact ⟨by rw [branch]; exact small,table (.inr value),by rw [branch]; exact h.reached _⟩
  · cases kind

/-- **A word of 8 bytes is right** if it has the address, and either nothing moves the file or the loader adds the place. -/
theorem points (h : Here c k S) {site : Nat} {addend : Int} (small : S < 2^64)
    (word : c.view.word c.bytes site = some (.fixed (((S : Int)+addend) % 2^64).toNat) ∧ c.file.still site 8 = true ∧ c.view.kind = 2 ∨
      c.view.word c.bytes site = some (.moved (((S : Int)+addend) % 2^64).toNat) ∧ ∃ g n off, c.place k = .inside g n off) : c.points site k addend = true := by
  have back : ((((((S : Int)+addend) % 2^64).toNat : Int)-addend) % 2^64).toNat = S := by omega
  have stands := h.stands addend true
  have moves := h.moves
  unfold Case.points
  rcases word with ⟨word,still,fixed⟩ | ⟨word,g,n,off,at_⟩
  · simp only [word,back,still,stands,Bool.true_and]
    cases h with
    | inside _ _ at_ => simp [at_,fixed]
    | number _ at_ => simp [at_]
  · simp only [word,back,at_,moves,stands,Bool.not_false,Bool.true_and]

#print axioms meant
#print axioms points
end FieldPlaces
