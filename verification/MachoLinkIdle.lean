import MachoLinkResolve

/-! Links in which no archive member replaces tentative storage. For these it makes no difference whether the linker looks for such members (`Rules.overrides`), as Apple's and Bald do. -/
namespace MachoLink
open CoreLink Std

/-- Files and archive members after the names are resolved, and before the search for such members. -/
def Resolved.walked (start : Resolved) (pools : List (List Candidate)) (roots : List String) (lax : Bool) : Result (Choosing × Pool Task) :=
  let all := pools.flatten.zipIdx.map fun (c,place) => { c with place }
  let (pool,work) := all.foldl (init := (#[],[])) fun (pool,work) c =>
    if c.always then (pool,c.tasks :: work)
    else (pool.push (some c.tasks),(c.summary.offers.toList.map fun o => .offer o.name pool.size c.position) :: work)
  Choosing.walk.run { resolved := start, lax } pool ((roots.map fun name => .need ⟨name,0,true,true⟩) ++ work.reverse.flatten)

theorem Resolved.run_walked (start : Resolved) (pools : List (List Candidate)) (roots : List String) (rules : Rules) :
    Resolved.run start pools roots rules = (do let (c,pool) ← start.walked pools roots rules.lax; let c ← c.finish rules pool; return c.resolved.reorder (c.order rules.byPlace)) := rfl

/-- Without tentative storage that a name still has, there is nothing to replace. -/
theorem Choosing.better_none {c : Choosing} (none_ : ∀ g ∈ c.resolved.table.globals.toList, (g.chosen.bind (·.claim.common)).isSome = false) (pool : Pool Task) : c.better pool = [] := by
  unfold Choosing.better
  have : c.resolved.table.globals.toList.filter (fun g => (g.chosen.bind (·.claim.common)).isSome) = [] := List.filter_eq_nil_iff.mpr fun g h => by rw [none_ g h]; decide
  rw [this]
  rfl

/-- **The link is the same with and without that search,** if it finds nothing. -/
theorem Resolved.run_idle {start : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules}
    (idle : ∀ c pool, start.walked pools roots rules.lax = .ok (c,pool) → c.better pool = []) :
    Resolved.run start pools roots rules = Resolved.run start pools roots { rules with overrides := false } := by
  rw [Resolved.run_walked,Resolved.run_walked]
  cases w : start.walked pools roots rules.lax with
  | error e => rfl
  | ok x =>
    obtain ⟨c,pool⟩ := x
    have same : c.finish rules pool = .ok c := by
      unfold Choosing.finish
      split
      · unfold Choosing.improve; rw [idle c pool w]
      · rfl
    change (c.finish rules pool >>= fun c => _) = (c.finish { rules with overrides := false } pool >>= fun c => _)
    rw [same]; rfl

/-- The linker doesn't look for such members, or finds none. -/
def Resolved.Idle (start : Resolved) (pools : List (List Candidate)) (roots : List String) (rules : Rules) : Prop :=
  rules.overrides = false ∨ ∀ c pool, start.walked pools roots rules.lax = .ok (c,pool) → c.better pool = []

theorem Resolved.Idle.plain {start r : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} (idle : start.Idle pools roots rules)
    (linked : Resolved.run start pools roots rules = .ok r) : Resolved.run start pools roots { rules with overrides := false } = .ok r := by
  rcases idle with h | h
  · rw [← linked,← h]
  · rw [← Resolved.run_idle h]; exact linked

#print axioms Choosing.better_none
#print axioms Resolved.run_idle
end MachoLink
