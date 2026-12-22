import MachoLinkImageChain

/-! The reader of a chain finds exactly the pointers that dyld visits. -/
namespace MachoLink.Image
open CoreLink

/-- The words from `address` to the end of their chain. Each one says how
far away the next is, and the last one says zero. -/
inductive Chain (b : ByteArray) (f : Format) (r : Region) (stop : Nat) : Nat → List (Nat × Nat) → Prop
  | last {address p word : Nat} : address < stop → r.position address 8 = some p → field b p 8 = .ok word →
      f.next word = 0 → Chain b f r stop address [(address,word)]
  | more {address p word : Nat} {rest} : address < stop → r.position address 8 = some p → field b p 8 = .ok word →
      f.next word ≠ 0 → Chain b f r stop (address+f.next word) rest → Chain b f r stop address ((address,word) :: rest)

variable {b : ByteArray} {f : Format} {r : Region} {stop : Nat}

theorem follow_chain : ∀ {n address ws}, follow b f r stop n address = .ok ws → Chain b f r stop address ws
  | 0, _, _, h => by simp [follow] at h
  | n+1, address, ws, h => by
    simp only [follow,require,bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i inside
      split at inside
      · rename_i before
        have before := of_decide_eq_true before
        split at h
        · rename_i p place
          split at h
          · contradiction
          · rename_i word value
            split at h
            · rename_i last
              simp only [pure,Except.pure,Except.ok.injEq] at h
              exact h ▸ .last before place value last
            · rename_i more
              split at h
              · contradiction
              · rename_i rest found
                simp only [pure,Except.pure,Except.ok.injEq] at h
                exact h ▸ .more before place value more (follow_chain found)
        · contradiction
      · contradiction

theorem chain_follow {address ws} (h : Chain b f r stop address ws) :
    ∀ {n}, ws.length ≤ n → follow b f r stop n address = .ok ws := by
  induction h with
  | last before place value last =>
    intro n enough
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by simp at enough; omega⟩
    simp [follow,require,bind,Except.bind,before,place,value,last,pure,Except.pure]
  | more before place value more _ ih =>
    intro n enough
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by simp at enough; omega⟩
    have rest := ih (n := m) (by simpa using enough)
    simp [follow,require,bind,Except.bind,before,place,value,more,rest,pure,Except.pure]

theorem next_far (f : Format) {word : Nat} (h : f.next word ≠ 0) : 4 ≤ f.next word := by
  cases f <;> simp only [Format.next,Format.stride] at * <;> omega

/-- A chain on a page is too short to exhaust the steps that `chains` allows. -/
theorem chain_short {address ws} (h : Chain b f r stop address ws) : 4*ws.length ≤ stop-address+3 := by
  induction h with
  | last => simp; omega
  | @more address _ word _ _ _ _ more rest ih =>
    have := next_far f more
    have : address+f.next word < stop := by cases rest <;> assumption
    simp only [List.length_cons]
    omega

/-- **The reader accepts a page exactly when a chain starts there**, and
returns the words of that chain. -/
theorem follow_exact {page start ws} :
    follow b f r (start+page) (page/4+1) start = .ok ws ↔ Chain b f r (start+page) start ws :=
  ⟨follow_chain,fun h => chain_follow h (by have := chain_short h; omega)⟩

end MachoLink.Image
