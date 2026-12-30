import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-! A table of names by open addressing with linear probing, in which a slot has the number of a name. Several threads may fill it at once. -/
namespace MachoNameTable

/-- The number in each slot. -/
abbrev Slots := Nat → Option Nat

/-- `n` is how many slots there are. Number `p` stands for the name `name p`, and `home p` is where a search for that begins. -/
structure Names (κ : Type) where
  n : Nat
  name : Nat → κ
  home : Nat → Nat
  some_ : 0 < n
  same : ∀ {p q}, name p = name q → home p = home q

variable {κ : Type} (N : Names κ)

/-- The slot that a search for the name of `p` reaches after `j` others. -/
def Names.spot (p j : Nat) : Nat := (N.home p + j) % N.n

/-- **What a table keeps.** From a name's home up to its slot, all slots have other names. -/
def Good (A : Slots) : Prop :=
  ∀ s p, s < N.n → A s = some p → ∃ j < N.n, s = N.spot p j ∧ ∀ i < j, ∃ q, A (N.spot p i) = some q ∧ N.name q ≠ N.name p

/-- All numbers in the table are below `limit`. -/
def Under (limit : Nat) (A : Slots) : Prop := ∀ s p, s < N.n → A s = some p → p < limit

/-- **What threads do to a slot.** It keeps its name for good, and its number only becomes lower. -/
def Grows (A B : Slots) : Prop := ∀ s p, s < N.n → A s = some p → ∃ q ≤ p, B s = some q ∧ N.name q = N.name p

variable {N} {A B C : Slots}

theorem spot_lt (p j : Nat) : N.spot p j < N.n := Nat.mod_lt _ N.some_

theorem Grows.refl : Grows N A A := fun _ p _ h => ⟨p,Nat.le_refl _,h,rfl⟩

theorem Grows.trans (h : Grows N A B) (h' : Grows N B C) : Grows N A C := fun s p lt e =>
  let ⟨_,l,e,n⟩ := h s p lt e
  let ⟨r,l',e',n'⟩ := h' s _ lt e
  ⟨r,l'.trans l,e',n'.trans n⟩

/-- No two slots have the same name. -/
theorem Good.apart (h : Good N A) {s t p q : Nat} (hs : s < N.n) (ht : t < N.n) (a : A s = some p) (b : A t = some q) (e : N.name p = N.name q) : s = t := by
  obtain ⟨j,_,rfl,before⟩ := h s p hs a
  obtain ⟨k,_,rfl,before'⟩ := h t q ht b
  have spots : ∀ i, N.spot p i = N.spot q i := fun i => by simp only [Names.spot,N.same e]
  rcases Nat.lt_trichotomy j k with l | l | l
  · obtain ⟨x,hx,ne⟩ := before' j l
    rw [← spots,a] at hx; cases hx; exact absurd e ne
  · rw [l]; exact spots k
  · obtain ⟨x,hx,ne⟩ := before k l
    rw [spots,b] at hx; cases hx; exact absurd e.symm ne

/-- A search that passes other names only gets to a free slot, or to its name, before it is back where it began. -/
theorem Good.room (h : Good N A) {limit : Nat} (u : Under N limit A) (few : limit < N.n) (p : Nat)
    (full : ∀ i < N.n, ∃ q, A (N.spot p i) = some q) : False := by
  have all : ∀ s : Fin N.n, ∃ q, A s = some q := fun s => by
    obtain ⟨q,hq⟩ := full ((s.val + (N.n - N.home p % N.n)) % N.n) (Nat.mod_lt _ N.some_)
    refine ⟨q,?_⟩
    rw [← hq]
    congr 1
    have : N.home p % N.n < N.n := Nat.mod_lt _ N.some_
    unfold Names.spot
    rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod,Nat.add_mod (N.home p),← Nat.add_mod_mod (N.home p % N.n)]
    have : (N.home p % N.n + (s.val + (N.n - N.home p % N.n))) = s.val + N.n := by omega
    simp only [Nat.add_mod_mod,this,Nat.add_mod_right,Nat.mod_eq_of_lt s.isLt]
  choose f hf using all
  have := Fintype.card_le_of_injective (fun s => (⟨f s,u s _ s.isLt (hf s)⟩ : Fin limit)) fun a b e => by
    simp only [Fin.mk.injEq] at e
    exact Fin.ext (h.apart a.isLt b.isLt (hf a) (hf b) (by rw [e]))
  simp at this; omega

/-- A search passes other names only, up to `j`. -/
def Passed (N : Names κ) (A : Slots) (p j : Nat) : Prop := ∀ i < j, ∃ q, A (N.spot p i) = some q ∧ N.name q ≠ N.name p

theorem Passed.grows {p j : Nat} (h : Passed N A p j) (g : Grows N A B) : Passed N B p j := fun i lt =>
  let ⟨q,e,ne⟩ := h i lt
  let ⟨r,_,e',same⟩ := g _ q (spot_lt p i) e
  ⟨r,e',same ▸ ne⟩

/-- Whatever a table grows by, a slot can get a number of the name that it has. -/
theorem Good.set (h : Good N A) {s p q : Nat} (a : A s = some q) (e : N.name p = N.name q) (le : p ≤ q) :
    Good N (Function.update A s (some p)) ∧ Grows N A (Function.update A s (some p)) := by
  have g : Grows N A (Function.update A s (some p)) := fun t r _ x => by
    by_cases c : t = s
    · subst c; rw [a] at x; cases x; exact ⟨p,le,by simp,e⟩
    · exact ⟨r,Nat.le_refl _,by simp [c,x],rfl⟩
  refine ⟨fun t r lt x => ?_,g⟩
  by_cases c : t = s
  · subst c
    simp only [Function.update_self,Option.some.injEq] at x; subst x
    obtain ⟨j,hj,at_,before⟩ := h t q lt a
    have spots : ∀ i, N.spot p i = N.spot q i := fun i => by simp only [Names.spot,N.same e]
    refine ⟨j,hj,by rw [spots]; exact at_,fun i li => ?_⟩
    rw [spots,e]
    exact Passed.grows before g i li
  · simp only [ne_eq,c,not_false_eq_true,Function.update_of_ne] at x
    obtain ⟨j,hj,at_,before⟩ := h t r lt x
    exact ⟨j,hj,at_,Passed.grows before g⟩

/-- A search that found a free slot can put its name there. -/
theorem Good.claim (h : Good N A) {p j : Nat} (lt : j < N.n) (before : Passed N A p j) (free : A (N.spot p j) = none) :
    Good N (Function.update A (N.spot p j) (some p)) ∧ Grows N A (Function.update A (N.spot p j) (some p)) := by
  have g : Grows N A (Function.update A (N.spot p j) (some p)) := fun t r _ x => by
    by_cases c : t = N.spot p j
    · rw [c,free] at x; cases x
    · exact ⟨r,Nat.le_refl _,by simp [c,x],rfl⟩
  refine ⟨fun t r lt' x => ?_,g⟩
  by_cases c : t = N.spot p j
  · rw [c,Function.update_self] at x; cases x
    exact ⟨j,lt,c,Passed.grows before g⟩
  · simp only [ne_eq,c,not_false_eq_true,Function.update_of_ne] at x
    obtain ⟨k,hk,at_,b⟩ := h t r lt' x
    exact ⟨k,hk,at_,Passed.grows b g⟩

/-- What one thread knows after it has inserted the name of `p`, which every later table still says. -/
def Entered (N : Names κ) (A : Slots) (p s : Nat) : Prop := s < N.n ∧ ∃ q ≤ p, A s = some q ∧ N.name q = N.name p

theorem Entered.grows {p s : Nat} (h : Entered N A p s) (g : Grows N A B) : Entered N B p s :=
  let ⟨lt,q,le,e,same⟩ := h
  let ⟨r,le',e',same'⟩ := g s q lt e
  ⟨lt,r,le'.trans le,e',same'.trans same⟩

/-- **After all threads have inserted their names, in whatever order, each name has one slot, which has its lowest number.** -/
theorem entered_all (h : Good N A) {count : Nat} {slot : Nat → Nat} (all : ∀ p < count, Entered N A p (slot p)) :
    ∀ p < count, (∀ q < count, slot p = slot q ↔ N.name p = N.name q) ∧
      ∃ r, A (slot p) = some r ∧ r ≤ p ∧ N.name r = N.name p ∧ ∀ q < r, N.name q ≠ N.name p := by
  intro p hp
  obtain ⟨lt,r,le,e,same⟩ := all p hp
  have iff : ∀ q < count, slot p = slot q ↔ N.name p = N.name q := by
    intro q hq
    obtain ⟨lt',r',_,e',same'⟩ := all q hq
    constructor
    · intro x; rw [← x,e] at e'; cases e'; exact same.symm.trans same'
    · intro x; exact h.apart lt lt' e e' (same.trans (x.trans same'.symm))
  refine ⟨iff,r,e,le,same,fun q hq x => ?_⟩
  obtain ⟨_,r',le',e',_⟩ := all q (by omega)
  rw [← (iff q (by omega)).mpr x.symm,e] at e'
  cases e'; omega

/-- A search in a finished table finds the slot of a name, or a free one if there is none. -/
theorem Good.absent (h : Good N A) {p j : Nat} (before : Passed N A p j) (free : A (N.spot p j) = none) {s q : Nat} (lt : s < N.n) (e : A s = some q) :
    N.name q ≠ N.name p := by
  intro same
  obtain ⟨k,_,rfl,b⟩ := h s q lt e
  have spots : ∀ i, N.spot q i = N.spot p i := fun i => by simp only [Names.spot,N.same same]
  rcases Nat.lt_trichotomy j k with l | l | l
  · obtain ⟨x,hx,_⟩ := b j l
    rw [spots,free] at hx; cases hx
  · rw [spots,← l,free] at e; cases e
  · obtain ⟨x,hx,ne⟩ := before k l
    rw [← spots,e] at hx; cases hx; exact ne same

/-- What a table keeps depends only on the names of the numbers in it. -/
theorem Good.congr {N' : Names κ} {limit : Nat} (h : Good N A) (u : Under N limit A) (size : N'.n = N.n) (same : ∀ p < limit, N'.name p = N.name p ∧ N'.home p = N.home p) :
    Good N' A := by
  intro s p lt a
  rw [size] at lt
  obtain ⟨j,hj,at_,before⟩ := h s p lt a
  have spots : ∀ i, N'.spot p i = N.spot p i := fun i => by simp only [Names.spot,size,(same p (u _ _ lt a)).2]
  refine ⟨j,size ▸ hj,by rw [spots]; exact at_,fun i li => ?_⟩
  obtain ⟨q,e,ne⟩ := before i li
  exact ⟨q,by rw [spots]; exact e,by rw [(same q (u _ _ (spot_lt ..) e)).1,(same p (u _ _ lt a)).1]; exact ne⟩

/-! ## Numbers in the order of the first definitions -/

variable {α : Type} [DecidableEq α]

/-- The names that are not in `seen`, in the order in which they come first. -/
def firsts (seen : List α) : List α → List α
  | [] => []
  | n::ns => if n ∈ seen then firsts seen ns else n :: firsts (seen ++ [n]) ns

theorem firsts_nodup : ∀ (ns seen : List α), seen.Nodup → (seen ++ firsts seen ns).Nodup := by
  intro ns
  induction ns with
  | nil => intro seen h; simpa [firsts] using h
  | cons n ns ih =>
    intro seen h
    unfold firsts
    split
    · exact ih seen h
    · rename_i new
      have := ih (seen ++ [n]) (List.nodup_append.mpr ⟨h,by simp,by simp; exact fun a ha e => new (e ▸ ha)⟩)
      simpa using this

theorem firsts_more (n : α) : ∀ (ns seen : List α), firsts seen (ns ++ [n]) = firsts seen ns ++ if n ∈ seen ++ firsts seen ns then [] else [n] := by
  intro ns
  induction ns with
  | nil => intro seen; simp [firsts]
  | cons m ns ih =>
    intro seen
    simp only [List.cons_append,firsts]
    split
    · exact ih seen
    · rw [ih (seen ++ [m])]; simp

theorem mem_firsts {n : α} : ∀ (ns seen : List α), n ∈ seen ++ firsts seen ns ↔ n ∈ seen ∨ n ∈ ns := by
  intro ns
  induction ns with
  | nil => intro seen; simp [firsts]
  | cons m ns ih =>
    intro seen
    unfold firsts
    split
    · rename_i h; rw [ih]; constructor
      · rintro (x | x) <;> simp [x]
      · rintro (x | x)
        · exact .inl x
        · rcases List.mem_cons.mp x with rfl | x
          · exact .inl h
          · exact .inr x
    · have := ih (seen ++ [m])
      simp only [List.append_assoc,List.singleton_append] at this
      rw [this]; simp [or_assoc]

#print axioms entered_all
end MachoNameTable
