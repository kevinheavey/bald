import MachoLinkResolve
import CoreLinkClaims

/-! Which definition a name has in the Lean linker, as a function of all definitions of that name in their order: the first strong one, else the first weak
one. Tentative storage counts only if there is no other. -/
namespace MachoLink
open CoreLink

/-- Whether a definition is strong, weak or tentative. The lowest wins. -/
def Claim.rank (c : Claim) : Nat := if c.common.isSome then 2 else if c.weak then 1 else 0

theorem Claim.rank_le (c : Claim) : c.rank ≤ 2 := by
  unfold Claim.rank; split
  · exact Nat.le_refl _
  · split <;> decide

/-- The first of those with the lowest rank. -/
def best : List (Nat × Offer Claim) → Option (Nat × Offer Claim)
  | [] => none
  | e :: es => match best es with
    | none => some e
    | some b => some (if b.2.claim.rank < e.2.claim.rank then b else e)

theorem best_cons (e : Nat × Offer Claim) (es : List (Nat × Offer Claim)) :
    best (e :: es) = match best es with | none => some e | some b => some (if b.2.claim.rank < e.2.claim.rank then b else e) := rfl

theorem best_mem : ∀ {es : List (Nat × Offer Claim)} {b}, best es = some b → b ∈ es
  | [], _, h => by cases h
  | e :: es, b, h => by
    unfold best at h
    split at h
    · cases h; exact List.mem_cons_self
    · rename_i b' eq
      simp only [Option.some.injEq] at h
      split at h
      · exact List.mem_cons_of_mem _ (best_mem (h ▸ eq))
      · exact h ▸ List.mem_cons_self

/-- `best` is the definition of which no other has a lower rank, nor the same rank and an earlier place. -/
theorem best_is : ∀ {es : List (Nat × Offer Claim)} {i : Nat} {b : Nat × Offer Claim}, es[i]? = some b →
    (∀ (j : Nat) e, es[j]? = some e → b.2.claim.rank < e.2.claim.rank ∨ b.2.claim.rank = e.2.claim.rank ∧ i ≤ j) → best es = some b
  | [], _, _, h, _ => by simp at h
  | a :: es, 0, b, h, least => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at h; subst h
    rw [best_cons]
    cases c : best es with
    | none => rfl
    | some c' =>
      obtain ⟨j,hj⟩ := List.getElem?_of_mem (best_mem c)
      have : ¬ c'.2.claim.rank < a.2.claim.rank := by rcases least (j+1) c' (by simpa using hj) with h | h <;> omega
      simp [this]
  | a :: es, i+1, b, h, least => by
    rw [best_cons,best_is (es := es) (i := i) (b := b) (by simpa using h) fun j e he => (least (j+1) e (by simpa using he)).imp id fun h => ⟨h.1,by omega⟩]
    have : b.2.claim.rank < a.2.claim.rank := by rcases least 0 a rfl with h | h <;> omega
    simp [this]

/-- `best` one definition at a time, from the front. -/
def better (b : Option (Nat × Offer Claim)) (e : Nat × Offer Claim) : Option (Nat × Offer Claim) :=
  match b with
  | none => some e
  | some b => some (if e.2.claim.rank < b.2.claim.rank then e else b)

theorem better_best (a : Nat × Offer Claim) : ∀ es : List (Nat × Offer Claim), es.foldl better (some a) = match best es with
    | none => some a
    | some b => some (if b.2.claim.rank < a.2.claim.rank then b else a)
  | [] => rfl
  | e :: es => by
    rw [List.foldl_cons,better,better_best _ es,best_cons]
    cases best es with
    | none => rfl
    | some b =>
      by_cases p : e.2.claim.rank < a.2.claim.rank <;> by_cases q : b.2.claim.rank < e.2.claim.rank <;> by_cases r : b.2.claim.rank < a.2.claim.rank <;>
        simp [p,q,r] <;> omega

theorem foldl_best : ∀ es : List (Nat × Offer Claim), es.foldl better none = best es
  | [] => rfl
  | e :: es => by
    rw [List.foldl_cons,better,better_best,best_cons]

/-- The rank of a choice says how the next definition fares. -/
theorem join_rank {lax : Bool} {name : String} {old new : Claim} {r : Bool} {c : Claim} (ok : (if lax then Claim.first else Claim.join) name old new = .ok (r,c))
    (plain : new.rank < 2 ∨ old.rank < 2) :
    (r = true ↔ new.rank < old.rank) ∧ c.rank = min old.rank new.rank := by
  obtain ⟨oc,ow,oh,om⟩ := old
  obtain ⟨nc,nw,nh,nm⟩ := new
  cases lax <;> cases oc <;> cases nc <;> cases ow <;> cases nw <;>
    simp_all [Claim.first,Claim.join,Claim.rank] <;> (obtain ⟨rfl,rfl⟩ := ok; simp)

/-- **The definition that a name has,** if one of them is not tentative. -/
theorem winner_best {lax : Bool} {name : String} {es : List (Nat × Offer Claim)} {c : Option (Choice Claim)}
    (ok : winner (if lax then Claim.first else Claim.join) name es = .ok c) {b : Nat × Offer Claim} (is : best es = some b) (plain : b.2.claim.rank < 2) :
    ∃ x, c = some x ∧ x.file = b.1 ∧ x.symbol = b.2.symbol ∧ x.claim.rank = b.2.claim.rank := by
  -- Among tentative ones the choice can be another one than the first, but their rank is the same.
  have go : ∀ (es : List (Nat × Offer Claim)) (a : Option (Choice Claim)) (p : Option (Nat × Offer Claim)) (c : Option (Choice Claim)),
      (match a, p with
        | none, none => True
        | some x, some b => x.claim.rank = b.2.claim.rank ∧ (b.2.claim.rank < 2 → x.file = b.1 ∧ x.symbol = b.2.symbol)
        | _, _ => False) →
      es.foldlM (contest (if lax then Claim.first else Claim.join) name) a = .ok c →
      (match c, es.foldl better p with
        | none, none => True
        | some x, some b => x.claim.rank = b.2.claim.rank ∧ (b.2.claim.rank < 2 → x.file = b.1 ∧ x.symbol = b.2.symbol)
        | _, _ => False) := by
    intro es
    induction es with
    | nil => intro a p c h ok; cases ok; exact h
    | cons e es ih =>
      intro a p c h ok
      obtain ⟨d,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
      refine ih d (better p e) c ?_ ok
      cases a with
      | none =>
        cases p with
        | some _ => exact h.elim
        | none => cases one; exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
      | some x =>
        cases p with
        | none => exact h.elim
        | some b =>
          obtain ⟨same,at_⟩ := h
          unfold contest at one
          simp only at one
          split at one
          · cases one
          rename_i r claim joined
          cases one
          by_cases both : e.2.claim.rank < 2 ∨ x.claim.rank < 2
          · obtain ⟨won,rank⟩ := join_rank joined both
            unfold better
            simp only
            by_cases l : e.2.claim.rank < b.2.claim.rank
            · have : r = true := won.mpr (by omega)
              simp only [this,l,ite_true]
              exact ⟨by rw [rank]; omega,fun _ => by simp⟩
            · have : r = false := by
                cases r with
                | false => rfl
                | true => exact absurd (won.mp rfl) (by omega)
              simp only [this,l,ite_false,Bool.false_eq_true]
              exact ⟨by rw [rank]; omega,at_⟩
          · have top := Claim.rank_le
            have e2 : e.2.claim.rank = 2 := by have := top e.2.claim; omega
            have x2 : x.claim.rank = 2 := by have := top x.claim; omega
            have c2 : claim.rank = 2 := by
              have common : ∀ c : Claim, c.rank = 2 → ∃ n, c.common = some n := fun c h => by
                unfold Claim.rank at h
                split at h
                · exact Option.isSome_iff_exists.mp ‹_›
                · split at h <;> omega
              obtain ⟨n,hn⟩ := common _ e2
              obtain ⟨m,hm⟩ := common _ x2
              have : (Claim.join name x.claim e.2.claim) = .ok (r,claim) := by
                cases lax
                · simpa using joined
                · simp only [ite_true,Claim.first] at joined
                  split at joined
                  · rename_i eq; rw [eq]; exact joined
                  · rename_i eq; simp [Claim.join,hn,hm] at eq
              simp only [Claim.join,hn,hm,Except.ok.injEq,Prod.mk.injEq] at this
              rw [← this.2]
              split
              · rfl
              · split <;> rfl
            unfold better
            simp only [show ¬ e.2.claim.rank < b.2.claim.rank by omega,ite_false]
            cases r <;> exact ⟨by simp; omega,fun h => by omega⟩
  have := go es none none c trivial ok
  rw [foldl_best,is] at this
  cases c with
  | none => exact this.elim
  | some x => exact ⟨x,rfl,(this.2 plain).1,(this.2 plain).2,this.1⟩

end MachoLink
