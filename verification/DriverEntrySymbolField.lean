import LinkRoutes
import SystemLinkMeaning

/-! ELF64 e_entry in the last stores of the static driver. No restrictions
on the old bytes or the order of stores outside this field. -/
namespace DriverEntrySymbol
open LinkRoutes Relr SystemLink SystemLink.Meaning

/-- Each byte is written, and all stores to that byte agree. -/
def WritesEntry (ws : Stores) (addr : Nat) : Prop :=
  ∀ i (h : i < (octets 8 addr).length),
    (∃ v, (24+i,v) ∈ ws) ∧ ∀ v, (24+i,v) ∈ ws → v.toNat = (octets 8 addr)[i]

private theorem lastByte {p x : Nat} (b : ByteArray) (ws : Stores) (room : p < b.size)
    (prior : Elf.bytes b p = x ∨ ∃ v, (p,v) ∈ ws)
    (agree : ∀ v, (p,v) ∈ ws → v.toNat = x) : Elf.bytes (write b ws) p = x := by
  induction ws generalizing b with
  | nil => simpa [write] using prior
  | cons w ws ih =>
    obtain ⟨q,v⟩ := w
    have size : (store b (q,v)).size = b.size := Array.size_setIfInBounds
    apply ih _ (size.symm ▸ room) _ (fun u m => agree u (List.mem_cons_of_mem _ m))
    have byte : Elf.bytes (store b (q,v)) p = if q = p then v.toNat else Elf.bytes b p := by
      rw [Elf.bytes,dite_eq_left (show p < (store b (q,v)).size by rwa [size]),
        Elf.bytes,dite_eq_left room]
      change ((b.data.setIfInBounds q v)[p]'(by simpa using (show p < b.data.size from room))).toNat = _
      rw [Array.getElem_setIfInBounds (show p < b.data.size from room)]
      split <;> rfl
    rw [byte]
    by_cases eq : q = p
    · subst q
      exact .inl (by simpa using agree v (by simp))
    · rcases prior with old | ⟨u,m⟩
      · exact .inl (by rwa [ite_eq_right eq])
      · exact .inr ⟨u,(List.mem_cons.mp m).resolve_left (fun e => eq (congrArg Prod.fst e.symm))⟩

theorem field {ws : Stores} {addr : Nat} {b : ByteArray} (writes : WritesEntry ws addr)
    (room : 32 ≤ b.size) (fit : addr < 2^64) :
    Elf.number (write b ws) 24 8 = addr := by
  have len : (octets 8 addr).length = 8 := Store.word_size 8 addr false
  have same : Store.read (Elf.bytes (write b ws)) 24 8 = octets 8 addr := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [Store.read_at]
    exact lastByte _ _ (by omega) (.inr (writes i hj).1) (writes i hj).2
  unfold Elf.number
  rw [same,octetsValue _ _ fit]

set_option maxHeartbeats 1000000 in
/-- A successful open is essential. The invariants on an arbitrary View
alone say nothing about the value of its start field. -/
theorem opened {b : ByteArray} {r} {f : File} (ok : File.open b r = .ok f) :
    64 ≤ b.size ∧ f.view.start = Elf.number b 24 8 := by
  unfold File.open at ok
  split at ok
  · rename_i v read
    cases ok
    change _ ∧ v.start = _
    unfold View.read at read
    obtain ⟨u,parsed,done⟩ := CoreLink.bind_ok.mp read
    split at done
    · cases done
      change _ ∧ u.start = _
      obtain ⟨_,valid,h⟩ := CoreLink.bind_ok.mp parsed
      have check := CoreLink.require_ok.mp valid
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      refine ⟨check.1.1.1,?_⟩
      dsimp only at h
      obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
      obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
      repeat' first
        | obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
        | (cases h; rfl)
        | contradiction
        | split at h
    · contradiction
  · contradiction

#print axioms field
#print axioms opened
end DriverEntrySymbol
