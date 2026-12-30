import PeLinkReadProof

/-! The symbols of an object file as a list, where each knows its place. The proofs about Bald go through the file in the same order. -/
namespace PeLink
open CoreLink

/-- `rows` are the symbols of the file from `place` on. -/
def Chain (b : ByteArray) (h : Header) : Nat → List Row → Prop
  | place, [] => h.rows ≤ place
  | place, r :: rows => place < h.rows ∧ rowAt b h place = .ok r ∧ r.place = place ∧ place+r.aux < h.rows ∧ Chain b h (place+1+r.aux) rows

theorem rowAt_place {b : ByteArray} {h : Header} {place : Nat} {r : Row} (ok : rowAt b h place = .ok r) : r.place = place := by
  unfold rowAt at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; rfl
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; rfl

theorem rowsFrom_chain {b : ByteArray} {h : Header} : ∀ {n place : Nat} {done rows : Array Row}, h.rows-place = n → rowsFrom b h place done = .ok rows →
    ∃ more, rows.toList = done.toList ++ more ∧ Chain b h place more := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro place done rows left ok
  unfold rowsFrom at ok
  split at ok
  · rename_i lt
    obtain ⟨r,read,ok⟩ := bind_ok.mp ok
    obtain ⟨_,room,ok⟩ := bind_ok.mp ok
    have read := label_ok.mp read
    have room := require_ok.mp room
    obtain ⟨more,is,chain⟩ := ih _ (by omega) rfl ok
    exact ⟨r :: more,by rw [is]; simp,lt,read,rowAt_place read,by simpa using room,chain⟩
  · cases ok
    exact ⟨[],by simp,by unfold Chain; omega⟩

/-- The rows of an object are such a list. -/
theorem ObjectFile.Reads.chain {o : ObjectFile} {b : ByteArray} {h : Header} {rows : Array Row} (r : o.Reads b h rows) : Chain b h 0 rows.toList := by
  obtain ⟨more,is,chain⟩ := rowsFrom_chain rfl r.table
  simp at is
  rw [is]; exact chain

end PeLink
