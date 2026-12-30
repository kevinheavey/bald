import MachoNameChoice
import MachoLinkChoice

/-! Bald binds a name to the definition that the Lean linker chooses for it. -/
open CoreLink MachoLink
namespace MachoNameChosen
open MachoNameChoice (Def)

/-- How Bald's definitions of a name stand for those of the Lean linker, `es` in their order. `at_` gives the object and row of each. Bald keeps tentative storage
elsewhere, so that is not among them. -/
structure Stand (ds : List Def) (named : Nat) (es : List (Nat × Offer Claim)) (at_ : Nat × Offer Claim → Def) : Prop where
  into : ∀ e ∈ es, e.2.claim.rank < 2 → at_ e ∈ ds ∧ (at_ e).named = named ∧ ((at_ e).strong = true ↔ e.2.claim.rank = 0)
  onto : ∀ d ∈ ds, d.named = named → ∃ e ∈ es, e.2.claim.rank < 2 ∧ at_ e = d
  order : es.Pairwise fun a b => a.2.claim.rank < 2 → b.2.claim.rank < 2 → (at_ a).place < (at_ b).place

/-- **The definition with the least key is the one of the Lean linker's table.** With `choice_is` this says what Bald binds a name to. -/
theorem chosen_same {ds : List Def} (rows : MachoNameChoice.Rows ds) {named : Nat} {es : List (Nat × Offer Claim)} {at_ : Nat × Offer Claim → Def}
    (h : Stand ds named es at_) {b : Def} (hb : b ∈ ds) (bn : b.named = named) (least : ∀ e ∈ ds, e.named = named → b.key ≤ e.key)
    {lax : Bool} {text : String} {c : Option (Choice Claim)} (won : winner (if lax then Claim.first else Claim.join) text es = .ok c) :
    ∃ e ∈ es, e.2.claim.rank < 2 ∧ at_ e = b ∧ ∃ x, c = some x ∧ x.file = e.1 ∧ x.symbol = e.2.symbol := by
  obtain ⟨e,he,rank,eq⟩ := h.onto b hb bn
  obtain ⟨i,hi⟩ := List.getElem?_of_mem he
  have best_ : best es = some e := by
    refine best_is hi fun j a ha => ?_
    have am := List.mem_of_getElem? ha
    by_cases r : a.2.claim.rank < 2
    · obtain ⟨ad,an,strong⟩ := h.into a am r
      obtain ⟨_,_,es'⟩ := h.into e he rank
      have key := least _ ad an
      have pb := MachoNameChoice.place_lt rows hb
      have pa := MachoNameChoice.place_lt rows ad
      rw [eq] at es'
      unfold Def.key MachoNameChoice.key at key
      by_cases k : e.2.claim.rank = a.2.claim.rank
      · refine .inr ⟨k,?_⟩
        by_contra lt
        have before : (at_ a).place < (at_ e).place := by
          obtain ⟨il,ie⟩ := List.getElem?_eq_some_iff.mp hi
          obtain ⟨jl,je⟩ := List.getElem?_eq_some_iff.mp ha
          have := List.pairwise_iff_getElem.mp h.order j i jl il (by omega)
          rw [ie,je] at this; exact this r rank
        rw [eq] at before
        have same : b.strong = (at_ a).strong := by rw [Bool.eq_iff_iff,es',strong,k]
        rw [same] at key
        split at key <;> omega
      · left
        by_contra lt
        have a0 : a.2.claim.rank = 0 := by omega
        have e1 : b.strong = false := by rw [← Bool.not_eq_true,es']; omega
        rw [strong.mpr a0,e1] at key
        simp only [Bool.false_eq_true,ite_false,ite_true] at key; omega
    · left; omega
  obtain ⟨x,cx,file,symbol,_⟩ := winner_best won best_ rank
  exact ⟨e,he,rank,eq,x,cx,file,symbol⟩

#print axioms chosen_same
end MachoNameChosen
