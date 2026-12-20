import LinkResolve

namespace LinkResolve

/-!
A declarative extraction certificate uses positions in two independent
orders. The member supplying a demand is the first in archive order,
not necessarily the member that supplies the earliest eligible demand
if we were to walk members first.
-/

def First {α : Type} (P : α → Prop) (xs : List α) (x : α) : Prop :=
  P x ∧ ∃ before after, xs = before ++ x :: after ∧ ∀ y ∈ before, ¬P y

def Provides (k : Nat) (o : Object) : Prop :=
  ∃ d ∈ o.defs, d.key = k

def Supplied (live : List Object) (k : Nat) : Prop :=
  ∃ o ∈ live, Provides k o

def Eligible (live pool : List Object) (r : Ref) : Prop :=
  r.weak = false ∧ ¬Supplied live r.key ∧ Supplied pool r.key

def Pull (live pool : List Object) (o : Object) : Prop :=
  ∃ r, First (Eligible live pool) (live.flatMap Object.refs) r ∧
    First (Provides r.key) pool o

def Closed (live pool : List Object) : Prop :=
  ∀ r ∈ live.flatMap Object.refs, r.weak = false → Supplied pool r.key → Supplied live r.key

inductive Trace : List Object → List Object → List Object → Prop
  | stop {live pool} : Closed live pool → Trace live pool live
  | step {live pool o result} : Pull live pool o →
      Trace (live ++ [o]) (pool.erase o) result → Trace live pool result

private theorem first_iff {α : Type} {p : α → Bool} {P : α → Prop}
    (hp : ∀ a, p a = true ↔ P a) (xs : List α) (x : α) :
    xs.find? p = some x ↔ First P xs x := by
  simp only [List.find?_eq_some_iff_append, First, Bool.not_eq_true', ← Bool.not_eq_true, hp]

theorem provides_iff (k : Nat) (o : Object) : provides k o = true ↔ Provides k o := by
  simp [provides, Provides]

private theorem any_iff (pool : List Object) (k : Nat) :
    pool.any (provides k) = true ↔ Supplied pool k := by
  simp [List.any_eq_true, provides_iff, Supplied]

theorem pending_iff (live pool : List Object) (r : Ref) :
    pending live pool r = true ↔ Eligible live pool r := by
  simp only [pending, Eligible, Bool.and_eq_true, Bool.not_eq_true', and_assoc,
    ← Bool.not_eq_true (b := live.any _), any_iff]

theorem next_iff (live pool : List Object) (o : Object) :
    next live pool = some o ↔ Pull live pool o := by
  simp only [next, request, Option.bind_eq_some_iff, Pull,
    first_iff (pending_iff live pool), first_iff (provides_iff _)]

theorem stop_iff (live pool : List Object) : next live pool = none ↔ Closed live pool := by
  have eq : next live pool = none ↔ request live pool = none := by
    unfold next
    cases h : request live pool with
    | none => simp
    | some r =>
      obtain ⟨o, mem, provides_o⟩ :=
        ((pending_iff _ _ _).mp (List.find?_some h)).2.2
      simp only [Option.bind_some, List.find?_eq_none, reduceCtorEq, iff_false]
      exact fun no => no o mem ((provides_iff _ _).mpr provides_o)
  rw [eq, request, List.find?_eq_none]
  simp only [pending_iff, Eligible, Closed]
  constructor
  · intro h r member strong supplied
    apply Classical.byContradiction
    intro missing
    exact h r member ⟨strong, missing, supplied⟩
  · rintro h r member ⟨strong, missing, supplied⟩
    exact missing (h r member strong supplied)

theorem Pull.member {live pool : List Object} {o : Object} (h : Pull live pool o) :
    o ∈ pool := by
  obtain ⟨_, _, _, before, after, rfl, _⟩ := h
  simp

theorem drain_trace (n : Nat) (live pool : List Object) (fuel : pool.length ≤ n) :
    Trace live pool (drain n live pool) := by
  induction n generalizing live pool with
  | zero =>
    have empty : pool = [] := by simpa using fuel
    exact .stop (by simp [Closed, Supplied, empty])
  | succ n ih =>
    rw [drain]
    split
    · rename_i h
      exact .stop ((stop_iff _ _).mp h)
    · rename_i o h
      have hp := (next_iff _ _ _).mp h
      refine .step hp (ih _ _ ?_)
      rw [List.length_erase_of_mem hp.member]
      omega

theorem Trace.unique {live pool result : List Object} (t : Trace live pool result) :
    result = drain pool.length live pool := by
  induction t with
  | @stop live pool done =>
    cases pool with
    | nil => rfl
    | cons o rest => simp only [List.length_cons, drain, (stop_iff _ _).mpr done]
  | @step live pool o result pull _ ih =>
    cases pool with
    | nil => simpa using pull.member
    | cons h rest =>
      rw [List.length_erase_of_mem pull.member, List.length_cons, Nat.add_sub_cancel] at ih
      simp only [List.length_cons, drain, (next_iff _ _ _).mpr pull, ih]

theorem select_exact (i : Input) (os : List Object) :
    select i = os ↔ Trace i.regular i.archive os := by
  constructor
  · rintro rfl
    exact drain_trace _ _ _ (Nat.le_refl _)
  · exact fun t => t.unique.symm

/-- Every strong request anywhere in the resulting closure that could have
been served by the original inputs is served. This is before COMDAT
elimination, whose diagnostics are checked separately by 'valid'. -/
theorem Trace.closed {live pool result : List Object} (t : Trace live pool result) :
    Closed result (live ++ pool) := by
  induction t with
  | @stop live pool done =>
    rintro r mem strong ⟨o, source, hp⟩
    rcases List.mem_append.mp source with h | h
    · exact ⟨o, h, hp⟩
    · exact done r mem strong ⟨o, h, hp⟩
  | @step live pool o result _ _ ih =>
    rintro r mem strong ⟨x, source, hp⟩
    apply ih r mem strong
    refine ⟨x, ?_, hp⟩
    rcases List.mem_append.mp source with h | h
    · simp [h]
    · by_cases eq : x = o
      · simp [eq]
      · exact List.mem_append.mpr (.inr ((List.mem_erase_of_ne eq).mpr h))

theorem select_closed (i : Input) : Closed (select i) (i.regular ++ i.archive) :=
  ((select_exact _ _).mp rfl).closed

end LinkResolve
