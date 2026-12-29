import LinkRoutes
import RelrElf

/-! Recover ELF fields from the last header job. Earlier copies, including
overlapping writes by that job, may contain arbitrary values. -/
namespace LinkReference.Equivalence.DriverImageGuarded
open LinkRoutes Relr

def lastAt (ws : Stores) (p : Nat) : Option Nat :=
  (ws.reverse.find? (·.1 == p)).map (·.2.toNat)

private theorem byte (b : ByteArray) (ws : Stores) (p : Nat) (room : p < b.size) :
    Elf.bytes (write b ws) p = (lastAt ws p).getD (Elf.bytes b p) := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨q,v⟩ := w
    have size : (store b (q,v)).size = b.size := Array.size_setIfInBounds
    change Elf.bytes (write (store b (q,v)) ws) p = _
    rw [ih _ (size.symm ▸ room)]
    have one : Elf.bytes (store b (q,v)) p = if q = p then v.toNat else Elf.bytes b p := by
      rw [Elf.bytes,dite_eq_left (show p < (store b (q,v)).size by rwa [size]),
        Elf.bytes,dite_eq_left room]
      change ((b.data.setIfInBounds q v)[p]'(by simpa using (show p < b.data.size from room))).toNat = _
      rw [Array.getElem_setIfInBounds (show p < b.data.size from room)]
      split <;> rfl
    rw [one]
    unfold lastAt
    rw [List.reverse_cons,List.find?_append]
    cases ws.reverse.find? (·.1 == p) <;> by_cases eq : q = p <;> simp [eq]

def Field (ws : Stores) (p width x : Nat) : Prop :=
  ∀ i (h : i < (octets width x).length), lastAt ws (p+i) = some (octets width x)[i]

theorem Field.read {ws : Stores} {p width x : Nat} (h : Field ws p width x)
    (b : ByteArray) (room : p + width ≤ b.size) (fit : x < 256^width) :
    Elf.number (write b ws) p width = x := by
  have len : (octets width x).length = width := Store.word_size width x false
  have same : Store.read (Elf.bytes (write b ws)) p width = octets width x := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [Store.read_at,byte _ _ _ (by omega),h i hj]
    rfl
  unfold Elf.number
  rw [same,octetsValue _ _ fit]

/-- In GNU order for the direct pair, the stack row follows the LOADs.
Use the actual number of placed segments, with no fixed addresses. -/
structure Front (ws : Stores) (n : Nat) : Prop where
  start : Field ws 32 8 64
  count : Field ws 56 2 (n+1)
  stack : Field ws (64+n*56) 4 0x6474e551

#print axioms Field.read
end LinkReference.Equivalence.DriverImageGuarded
