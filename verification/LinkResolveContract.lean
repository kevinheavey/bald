import LinkResolveVisibility
import LinkResolveSections

namespace LinkResolve

/-!
Independent contract. The statement uses positions in the input and
archive orders, including positions of discarded groups. It does not
compare unordered sets of definitions: their order and multiplicity matter.
-/

open Classical in
noncomputable def available (os : List Object) : List Defn :=
  (os.flatMap Object.defs).filter fun d =>
    decide (¬Masked [] (os.flatMap Object.groups) d.sectionId)

noncomputable def ordered (os : List Object) (k : Nat) : List Defn :=
  (normalizeDefs (available os)).filter fun d => d.key == k

def Chosen (ds : List Defn) (d : Defn) : Prop :=
  First (fun x => x.weak = false) ds d ∨
    ((∀ x ∈ ds, x.weak = true) ∧ ∃ tail, ds = d :: tail)

theorem available_eq {i : Input} {os : List Object} (h : Trace i.regular i.archive os) :
    unmasked i = available os := by
  rw [← (select_exact i _).mpr h]
  apply List.filter_congr
  intro d _
  apply Bool.eq_iff_iff.mpr
  simp [discarded, losers_exact]

theorem ordered_eq {i : Input} {os : List Object} (h : Trace i.regular i.archive os)
    (k : Nat) : candidates i k = ordered os k := by
  simp only [candidates, surviving, available_eq h, ordered]

theorem winner_exact (ds : List Defn) (d : Defn) :
    (spec ds).winner = some d ↔ Chosen ds d := by
  have first : (strong ds).head? = some d ↔ First (fun x => x.weak = false) ds d := by
    simp [strong, List.head?_filter, List.find?_eq_some_iff_append, First]
  have allWeak : (strong ds).head? = none ↔ ∀ x ∈ ds, x.weak = true := by
    simp [strong, List.head?_filter, List.find?_eq_none]
  simp only [Chosen, ← first, ← allWeak, ← List.head?_eq_some_iff, spec]
  cases (strong ds).head? <;> simp

theorem lookup_ordered {i : Input} {os : List Object}
    (h : Trace i.regular i.archive os) (k : Nat) (d : Defn) :
    lookup i k = some d ↔ Chosen (ordered os k) d := by
  rw [lookup, resolve_exact, ordered_eq (i := i) h, winner_exact]

/-- Multiplicity includes two strong definitions in the same object. -/
def Admissible (os : List Object) : Prop :=
  (∀ k, ((ordered os k).filter (fun d => !d.weak)).length ≤ 1) ∧
  (∀ r ∈ os.flatMap Object.refs, r.weak = false → ordered os r.key ≠ [])

theorem accepted_exact (i : Input) :
    valid i = true ↔ ∃ os, Trace i.regular i.archive os ∧ Admissible os := by
  have eq (os : List Object) (h : Trace i.regular i.archive os) : Sound i ↔ Admissible os := by
    unfold Sound Admissible
    simp only [strong, ordered_eq (i := i) h, (select_exact i os).mpr h]
  rw [valid_exact]
  constructor
  · intro h
    have t := (select_exact i _).mp rfl
    exact ⟨_, t, (eq _ t).mp h⟩
  · rintro ⟨os, t, h⟩
    exact (eq os t).mpr h

/-!
The Kani step for ordinary bindings retains only the first weak and
first strong identities. Lift these summaries, including the collision
bit accumulated by a strict caller, to an arbitrary number of events.
-/

structure Prefix where
  weak : Option Defn
  hard : Option Defn
  collision : Bool

def Prefix.start : Prefix := ⟨none, none, false⟩

def Prefix.put (p : Prefix) (d : Defn) : Prefix :=
  if d.weak then {p with weak := p.weak.or (some d)}
  else {p with hard := p.hard.or (some d), collision := p.collision || p.hard.isSome}

def Prefix.result (p : Prefix) : Binding :=
  ⟨p.hard.or p.weak, p.collision⟩

def Prefix.Inv (p : Prefix) : Prop :=
  (∀ d, p.weak = some d → d.weak = true) ∧
  (∀ d, p.hard = some d → d.weak = false)

theorem Prefix.put_inv (p : Prefix) (d : Defn) (h : p.Inv) :
    (p.put d).Inv := by
  cases w : p.weak <;> cases s : p.hard <;> cases k : d.weak <;>
    simp_all [Inv, put]

theorem Prefix.put_result (p : Prefix) (d : Defn) (h : p.Inv) :
    (p.put d).result = bind p.result d := by
  cases w : p.weak <;> cases s : p.hard <;> cases k : d.weak <;>
    simp_all [Inv, put, result, bind]

theorem Prefix.fold (ds : List Defn) (p : Prefix) (h : p.Inv) :
    (ds.foldl Prefix.put p).result = ds.foldl bind p.result := by
  induction ds generalizing p with
  | nil => rfl
  | cons d rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (put_inv p d h), put_result p d h]

theorem prefix_exact (ds : List Defn) :
    (ds.foldl Prefix.put Prefix.start).result = spec ds := by
  rw [Prefix.fold _ _ (by simp [Prefix.start, Prefix.Inv]), ← resolve_exact]
  rfl

end LinkResolve
