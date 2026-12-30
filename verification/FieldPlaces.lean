import FieldMeans

/-! The addresses that a layout gives to the symbols are ones that the claim accepts, for every kind of field. This is about any linker: `Here` is what the layout says about a symbol, and
`FieldMeans.Meant` what a field needs. -/
open SystemLink SystemLink.Meaning
namespace FieldPlaces
variable {c : Case} {k : Key} {S : Nat}

/-- The symbol is at `S` in this file. Its section has a place and isn't merged, or it is a number, or a weak one that is missing, or a library has it and this file stands in for it: with an entry of the PLT
that everybody uses as the address, or with a copy of the variable. No resolver has a say. -/
inductive Here (c : Case) (k : Key) : Nat → Prop
  | inside {g n off b} (own : c.dynamic k = false) (plain : c.indirect k = false) (at_ : c.place k = .inside g n off) (whole : Case.mergeable c.link.source.files[g]!.sections[n]! = false)
      (home : c.places.base[((g,n) : Section)]? = some b) : Here c k (b+off)
  | number {a} (own : c.dynamic k = false) (at_ : c.place k = .absolute a) : Here c k a
  | missing (own : c.dynamic k = false) (at_ : c.place k = .missing) : Here c k 0
  | shared {l i a} (at_ : c.place k = .shared l i) (there : ∀ seen, c.stands k a 0 seen = true) : Here c k a

/-- Everybody finds the symbol there. -/
theorem Here.stands (h : Here c k S) (addend : Int) (seen : Bool) : c.stands k S addend seen = true := by
  cases h with
  | inside own plain at_ whole home =>
    unfold Case.stands Case.home
    simp [at_,own,plain,whole,home]
  | number _ at_ => unfold Case.stands; simp [at_]
  | missing _ at_ => unfold Case.stands; simp [at_]
  | shared at_ there =>
    have := there seen
    unfold Case.stands at this ⊢
    simp only [at_] at this ⊢
    exact this

/-- In a file with a fixed place every address moves with it. -/
theorem mobile (fixed : c.view.kind = 2) : c.immobile k = false := by unfold Case.immobile; simp [fixed]

/-- So does each address in the file, wherever it is. -/
theorem mobile_inside {g n off : Nat} (at_ : c.place k = .inside g n off) : c.immobile k = false := by unfold Case.immobile; simp [at_]

/-- A call gets there, too, also if the function is missing. Code only goes to the start of a variable of a library. -/
theorem Here.reached (h : Here c k S) {addend : Int} (moves : c.immobile k = false ∨ c.place k = .missing) (start : ∀ l i, c.place k = .shared l i → c.plan.function k = false → addend = 0) :
    c.reaches k S addend = true := by
  have stands := h.stands addend false
  unfold Case.reaches
  cases h with
  | inside own _ at_ => simp [at_] at moves; simp [own,at_,stands,moves]
  | number own at_ => simp [at_] at moves; simp [own,at_,stands,moves]
  | missing own at_ => simp [own,at_]
  | shared at_ there =>
    simp [at_] at moves
    have here := there false
    have start := start _ _ at_
    unfold Case.stands at here
    simp only [at_] at here ⊢
    split
    · cases f : c.plan.function k with
      | true => rw [f] at here; simp only [ite_true,Bool.and_eq_true] at here; simp [here.2]
      | false => rw [f] at here; simp only [ite_false,Bool.false_eq_true] at here; simp [here,start f]
    · simp [moves,stands]

/-- The fields that an address of the symbol settles by itself: not a word of 8 bytes, which the loader may fill, and no use of the GOT. -/
def direct (rule : Rule) (fixed : Bool) : Bool := match rule.value with
  | .address => rule.width != 8 && fixed
  | .relative | .branch | .fromTable | .branchFromTable => true
  | _ => false

variable {base file : Nat} {d : Contribution} {r : Reloc} {m : SystemLink.Meaning} {rule : Rule}

/-- **An address from the layout is right for each such field.** -/
theorem meant (h : Here c (c.link.key file r.symbol) S) (kind : direct rule (c.view.kind == 2) = true) (small : S < 2^64) (symbol : m.symbol = S) (branch : m.branch = S)
    (moves : rule.value ≠ .address → c.immobile (c.link.key file r.symbol) = false ∨ (rule.value = .branch ∨ rule.value = .branchFromTable) ∧ c.place (c.link.key file r.symbol) = .missing)
    (start : ∀ l i, c.place (c.link.key file r.symbol) = .shared l i → c.plan.function (c.link.key file r.symbol) = false → (rule.value = .branch → r.addend = -4) ∧ (rule.value = .branchFromTable → r.addend = 0))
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
    have moves : c.immobile (c.link.key file r.symbol) = false := (moves (by rw [value]; decide)).resolve_right (by rw [value]; simp)
    refine ⟨by rw [symbol]; exact small,?_⟩
    unfold FieldMeans.Reaches
    rw [symbol]
    split
    · exact h.reached (.inl moves) fun _ _ _ _ => rfl
    · exact ⟨moves,h.stands _ _⟩
  · rename_i value
    simp only [value]
    exact ⟨by rw [branch]; exact small,by rw [branch]; exact h.reached ((moves (by rw [value]; decide)).imp_right (·.2)) fun l i a b => by have := (start l i a b).1 value; omega⟩
  · rename_i value
    simp only [value]
    exact ⟨by rw [symbol]; exact small,table (.inl value),(moves (by rw [value]; decide)).resolve_right (by rw [value]; simp),by rw [symbol]; exact h.stands _ _⟩
  · rename_i value
    simp only [value]
    exact ⟨by rw [branch]; exact small,table (.inr value),by rw [branch]; exact h.reached ((moves (by rw [value]; decide)).imp_right (·.2)) fun l i a b => (start l i a b).2 value⟩
  · cases kind

/-- **A word of 8 bytes is right** if it has the address, and either nothing moves the file or the loader adds the place. -/
theorem points (h : Here c k S) {site : Nat} {addend : Int} (small : S < 2^64)
    (word : c.view.word c.bytes site = some (.fixed (((S : Int)+addend) % 2^64).toNat) ∧ c.file.still site 8 = true ∧ c.view.kind = 2 ∨
      c.view.word c.bytes site = some (.moved (((S : Int)+addend) % 2^64).toNat) ∧ ((∃ g n off, c.place k = .inside g n off) ∨ ∃ l i, c.place k = .shared l i)) : c.points site k addend = true := by
  have back : ((((((S : Int)+addend) % 2^64).toNat : Int)-addend) % 2^64).toNat = S := by omega
  have stands := h.stands addend true
  unfold Case.points
  rcases word with ⟨word,still,fixed⟩ | ⟨word,where_⟩
  · simp only [word,back,still,stands,Bool.true_and]
    cases h with
    | inside _ _ at_ => simp [at_,fixed]
    | number _ at_ => simp [at_]
    | missing own at_ => simp [own,at_]
    | shared at_ _ => simp [at_,fixed]
  · rcases where_ with ⟨g,n,off,at_⟩ | ⟨l,i,at_⟩ <;> simp only [word,back,at_,show c.immobile k = false by unfold Case.immobile; simp [at_],stands,Bool.not_false,Bool.true_and]

#print axioms meant
#print axioms points
end FieldPlaces
