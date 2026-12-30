import WasmLinkFieldsBald
import WasmLinkKept

/-! Table entries go by the number of a function. So two functions with different numbers have different entries, and what the patcher
stores for the address of a function is its entry. See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning
open CoreLink

/-- **How Bald gives out table entries:** `entry` has one for the numbers of some functions, and no two have the same. -/
structure Assigned.Entered (a : Assigned) (x : Selected) (l : Link) (entry : Nat → Option Nat) : Prop where
  slot : ∀ t, a.slot t = (a.number x l t).bind entry
  one : ∀ m n s, entry m = some s → entry n = some s → m = n

/-- Functions with different numbers have different entries. -/
theorem Assigned.Entered.apart {a : Assigned} {x : Selected} {l : Link} {entry : Nat → Option Nat} (h : a.Entered x l entry)
    (functions : ∀ t u n, (a.slot t).isSome = true → (a.slot u).isSome = true → a.number x l t = some n → a.number x l u = some n → t = u) :
    ∀ t u s, a.slot t = some s → a.slot u = some s → t = u := by
  intro t u s ht hu
  have ht' := ht
  have hu' := hu
  rw [h.slot] at ht' hu'
  obtain ⟨m, hm, em⟩ := Option.bind_eq_some_iff.mp ht'
  obtain ⟨n, hn, en⟩ := Option.bind_eq_some_iff.mp hu'
  cases h.one _ _ _ em en
  exact functions t u m (by simp [ht]) (by simp [hu]) hm hn

/-- An address in the table is that of a function that the symbol means, or of what a loader may have in its place. -/
theorem Link.address_slot {l : Link} {f i : Nat} {near : Bool} {t : Thing} {offset : Nat} (h : l.address f i near = .ok (.thing (.slot t) offset)) :
    offset = 0 ∧ ∃ s u o, l.symbol? (f, i) = some s ∧ s.kind = .func ∧ l.referent f i = .ok (.thing u o) ∧ (t = u ∨ t = l.used f i u) := by
  have loader : ∀ kind name, l.options.loaderAddress kind name ≠ .slot t := by
    intro kind name
    unfold Options.loaderAddress
    split <;> nofun
  unfold Link.address at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  have hs : l.symbol? (f, i) = some s := by
    cases e : l.symbol? (f, i) <;> rw [e] at hs <;> cases hs; rfl
  dsimp only at h
  split at h
  · injection h with h; injection h with h; exact absurd h (loader _ _)
  split at h
  next func =>
    obtain ⟨u, hu, h⟩ := bind_ok h
    split at h
    · next m n sh o =>
      injection h with h
      injection h with h zero
      split at h
      · exact absurd h (loader _ _)
      · injection h with h
        exact ⟨zero.symm, s, _, _, hs, func, hu, .inl h.symm⟩
    · next v o _ =>
      obtain ⟨c, _, h⟩ := bind_ok h
      split at h
      · injection h with h
        split at h
        · cases h
        · injection h with h zero
          injection h with h
          exact ⟨zero.symm, s, _, _, hs, func, hu, .inr h.symm⟩
      · injection h with h
        injection h with h zero
        injection h with h
        exact ⟨zero.symm, s, _, _, hs, func, hu, .inr h.symm⟩
    · cases h
      exact absurd (referent_plain hu) id
  · -- Data is in no table.
    obtain ⟨_, _, h⟩ := bind_ok h
    exact absurd (referent_plain h) id

variable {r : Records} {x : Selected} {a : Assigned} {l : Link} {im : Image} {e : Nat → Option Nat}

/-- **`Owed.slots`**, for a function that no loader replaces. -/
theorem Records.Reads.entry (reads : r.Reads x a l) (sel : x.Fits l) (num : a.Fits x l im) (right : Chosen l) (entered : a.Entered x l e)
    (table : ∀ row n, r.slot row n = e n) {f i near t offset n} (is : l.address f i near = .ok (.thing (.slot t) offset))
    (still : ∀ u o, l.referent f i = .ok (.thing u o) → l.used f i u = u ∧ u.isLoaderAddress = false ∧ ∀ name, u ≠ .made name)
    (value : r.value (r.at_ f i) = some n) : offset = 0 ∧ ∀ s, r.slot (r.at_ f i) n = some s → im.at (.slot t) = some s := by
  obtain ⟨zero, s, u, o, hs, kind, means, which⟩ := l.address_slot is
  obtain ⟨same, plain, own⟩ := still u o means
  have t_ : t = u := by
    rcases which with w | w
    · exact w
    · exact w.trans same
  subst t_
  refine ⟨zero, fun k he => ?_⟩
  rw [table] at he
  rcases reads.number sel num right hs (by rw [kind]; nofun) (by rw [kind]; nofun) means plain value with at_ | ⟨name, own_⟩
  · rw [num.number] at at_ ⊢
    show a.slot t = some k
    rw [entered.slot, at_]
    exact he
  · exact absurd own_ (own name)

#print axioms Assigned.Entered.apart
#print axioms Records.Reads.entry
end WasmLink.Meaning
