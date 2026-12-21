import LinkResolve

namespace LinkResolve

/-! ## Group ownership by position, independent of the mask algorithm. -/

def Masked (seen : List Nat) (gs : List Group) (sid : Nat) : Prop :=
  ∃ before g after, gs = before ++ g :: after ∧ sid ∈ g.sections ∧
    (g.signature ∈ seen ∨ ∃ prior ∈ before, prior.signature = g.signature)

private theorem masked_cons (seen : List Nat) (g : Group) (gs : List Group) (s : Nat) :
    Masked seen (g :: gs) s ↔
      (s ∈ g.sections ∧ g.signature ∈ seen) ∨ Masked (g.signature :: seen) gs s := by
  constructor
  · rintro ⟨before, h, after, eq, member, prior⟩
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inl ⟨member, by simpa using prior⟩
    | cons first rest =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      refine .inr ⟨rest, h, after, rfl, member, ?_⟩
      simp only [List.mem_cons] at *
      rcases prior with h | ⟨p, rfl | h, eq⟩
      · exact .inl (.inr h)
      · exact .inl (.inl eq.symm)
      · exact .inr ⟨p, h, eq⟩
  · rintro (⟨member, prior⟩ | ⟨before, h, after, rfl, member, prior⟩)
    · exact ⟨[], g, gs, rfl, member, .inl prior⟩
    · refine ⟨g :: before, h, after, rfl, member, ?_⟩
      simp only [List.mem_cons] at *
      rcases prior with (eq | h) | ⟨p, mem, eq⟩
      · exact .inr ⟨g, .inl rfl, eq.symm⟩
      · exact .inl h
      · exact .inr ⟨p, .inr mem, eq⟩

theorem losers_exact (seen : List Nat) (gs : List Group) (s : Nat) :
    s ∈ losers seen gs ↔ Masked seen gs s := by
  induction gs generalizing seen with
  | nil => simp [Masked, losers]
  | cons g rest ih =>
    rw [masked_cons, losers]
    split
    · rename_i h
      have same : Masked (g.signature :: seen) rest s ↔ Masked seen rest s := by
        have mem (x : Nat) : x ∈ g.signature :: seen ↔ x ∈ seen := by
          simp only [List.mem_cons]
          exact ⟨fun hx => hx.elim (fun e => e.symm ▸ h) id, .inr⟩
        simp only [Masked, mem]
      simp [same, h, ih]
    · rename_i h
      simp [h, ih]

theorem unmasked_exact (i : Input) (d : Defn) :
    d ∈ unmasked i ↔
    (∃ o ∈ select i, d ∈ o.defs) ∧
    ¬Masked [] ((select i).flatMap Object.groups) d.sectionId := by
  simp [unmasked, discarded, losers_exact]

theorem candidates_exact (i : Input) (k : Nat) (d : Defn) :
    d ∈ candidates i k ↔
    ((d.common = none ∧ (∃ o ∈ select i, d ∈ o.defs) ∧
        ¬Masked [] ((select i).flatMap Object.groups) d.sectionId) ∨
      ∃ c ∈ allocations (unmasked i), c.defn = d) ∧ d.key = k := by
  simp only [candidates, surviving, normalizeDefs, ordinaryDefs, List.mem_filter, List.mem_append,
    List.mem_map, unmasked_exact, Option.isNone_iff_eq_none, beq_iff_eq]
  rw [and_comm (a := (_ ∧ _)) (b := d.common = none)]

/-! ## An independent, non-streaming specification of the binder -/

def strong (ds : List Defn) : List Defn := ds.filter fun d => !d.weak

def spec (ds : List Defn) : Binding :=
  ⟨(strong ds).head?.or ds.head?, decide (2 ≤ (strong ds).length)⟩

theorem spec_step (ds : List Defn) (d : Defn) :
    spec (ds ++ [d]) = bind (spec ds) d := by
  have step : strong (ds ++ [d]) = strong ds ++ strong [d] := by
    simp [strong]
  unfold spec
  rw [step]
  cases olds : strong ds with
  | nil =>
    cases ds with
    | nil => cases h : d.weak <;> simp [strong, bind, h]
    | cons x rest =>
      have weak : x.weak = true := by
        cases hx : x.weak <;> simp_all [strong]
      cases h : d.weak <;> simp [strong, bind, weak, h]
  | cons x rest =>
    have hx : x ∈ strong ds := by simp [olds]
    have hard : x.weak = false := by simpa [strong] using (List.mem_filter.mp hx).2
    cases rest <;> cases h : d.weak <;> simp [strong, bind, hard, h]

theorem resolve_exact (ds : List Defn) : resolve ds = spec ds := by
  have aux (xs ys : List Defn) : ys.foldl bind (spec xs) = spec (xs ++ ys) := by
    induction ys generalizing xs with
    | nil => simp
    | cons d rest ih =>
      rw [List.foldl_cons, ← spec_step, ih]
      simp
  simpa [resolve, show spec [] = ⟨none, false⟩ from rfl] using aux [] ds

theorem lookup_exact (i : Input) (k : Nat) :
    lookup i k = (strong (candidates i k)).head?.or (candidates i k).head? := by
  rw [lookup, resolve_exact, spec]

theorem lookup_missing (i : Input) (k : Nat) :
    lookup i k = none ↔ candidates i k = [] := by
  rw [lookup_exact]
  cases candidates i k with
  | nil => simp [strong]
  | cons h t => cases strong (h :: t) <;> simp

theorem lookup_member (i : Input) (k : Nat) (d : Defn) (h : lookup i k = some d) :
    d ∈ candidates i k := by
  rw [lookup_exact] at h
  cases e : strong (candidates i k) with
  | nil =>
    rw [e] at h
    cases c : candidates i k <;> simp [c] at h
    simp [h]
  | cons x rest =>
    rw [e] at h
    simp at h
    exact (List.mem_filter.mp (show d ∈ strong (candidates i k) by simp [e, h])).1

def Sound (i : Input) : Prop :=
  (∀ k, (strong (candidates i k)).length ≤ 1) ∧
  (∀ r ∈ (select i).flatMap Object.required, r.weak = false → candidates i r.key ≠ [])

theorem valid_exact (i : Input) : valid i = true ↔ Sound i := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, resolve_exact, spec,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, Option.isSome_iff_ne_none,
    ne_eq, lookup_missing, Sound]
  constructor
  · rintro ⟨unique, bound⟩
    constructor
    · intro k
      cases e : candidates i k with
      | nil => simp [strong]
      | cons d rest =>
        have hd : d ∈ candidates i k := by simp [e]
        obtain ⟨mem, eq⟩ := List.mem_filter.mp hd
        have key : d.key = k := by simpa using eq
        specialize unique d mem
        rw [key, e] at unique
        omega
    · intro r mem hard
      exact (bound r mem).resolve_left (by simp [hard])
  · rintro ⟨unique, bound⟩
    constructor
    · intro d _
      specialize unique d.key
      omega
    · intro r mem
      cases e : r.weak with
      | true => exact .inl rfl
      | false => exact .inr (bound r mem e)

end LinkResolve
