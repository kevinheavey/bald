import PeLinkBald
import PeLinkHandled

/-! The exception handlers that i386 objects register, in terms of what Bald looks up for them. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- **What a handler of the claim is for Bald**: the address that a relocation to the handler's symbol is computed for. `listed` is from the reader: only
inputs of the link register handlers, each by a symbol that they have. -/
theorem handler_meant {l : Link} {x : Selected} {a : Assigned} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im)
    (listed : ∀ f p k, l.object? f = some p → k ∈ p.handlers → (∃ o, x.object f = some o) ∧ (p.symbols[k]?).isSome = true) {v : Nat} (mem : v ∈ l.handlers im) :
    ∃ f o p k, x.object f = some o ∧ l.object? f = some p ∧ k ∈ p.handlers ∧ (x.to o k).bind (a.meant x) = some (.address v) := by
  unfold Link.handlers at mem
  obtain ⟨f,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,mem⟩ := List.mem_filterMap.mp mem
  cases hp : l.object? f with
  | none => rw [hp] at hk; simp at hk
  | some p =>
  rw [hp] at hk
  have hk : k ∈ p.handlers := by simpa using hk
  obtain ⟨⟨o,ho⟩,there⟩ := listed f p k hp hk
  split at mem
  · rename_i t offset hr
    obtain ⟨held,to_,is⟩ := hx.to_is ho hr (by rw [hp]; exact there)
    have mem : (im.at t).map (·+offset) = some v := by
      rw [← mem]
      unfold Link.reach
      split
      · rfl
      · unfold Image.reach
        cases t <;> simp [ha.fresh]
    obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp mem
    exact ⟨f,o,p,k,ho,hp,hk,by rw [to_,Option.bind_some]; exact meant_place hx ha is hn⟩
  · cases mem

/-- **The table has every handler,** if `found` has the address of each symbol that an object registers. -/
theorem handlers_found {l : Link} {x : Selected} {a : Assigned} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im)
    (listed : ∀ f p k, l.object? f = some p → k ∈ p.handlers → (∃ o, x.object f = some o) ∧ (p.symbols[k]?).isSome = true) {found : List Nat}
    (looked : ∀ f o p k v, x.object f = some o → l.object? f = some p → k ∈ p.handlers → (x.to o k).bind (a.meant x) = some (.address v) → v ∈ found) :
    ∀ v ∈ l.handlers im, v ∈ found := by
  intro v mem
  obtain ⟨f,o,p,k,ho,hp,hk,means⟩ := handler_meant hx ha listed mem
  exact looked f o p k v ho hp hk means

end PeLink.Meaning
