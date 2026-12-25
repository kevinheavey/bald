import LinkBindingMir
import LinkResolveContract
import LinkPlan

/-!
Lift the ordinary projection of Rust's select to a sequence of surviving
definitions. The caller supplies effective load order, so the callback
asking whether the incoming file was loaded earlier returns false.
-/
namespace LinkBinding
open LinkResolve LinkPlan

structure State where
  winner : Option Defn
  rank : Nat
  unique : Nat
  collision : Bool
  deriving DecidableEq, Repr

def rankOf : Option Defn → Nat
  | none => 0
  | some d => if d.weak then 1 else 3

def encode (allow : Bool) (b : Binding) : State :=
  ⟨b.winner, rankOf b.winner, 0, !allow && b.collision⟩

def initial : State := ⟨none,0,0,false⟩

structure Policy where
  lld : Bool
  allow : Bool
  extracted : Defn → Bool

/-- Carry the actual returned rank and UNIQUE state to the next call.
A state outside the translation domain declines the next transition. -/
def step (p : Policy) (s : State) (d : Defn) : Option State := do
  guard (s.unique == 0 && s.rank == rankOf s.winner)
  let old ← match s.rank with
    | 0 => some Mir.Rank.undef
    | 1 => some Mir.Rank.weak
    | 3 => some Mir.Rank.strong
    | _ => none
  let u := Mir.select old d.weak p.lld p.allow (p.extracted d) false false
  return ⟨if u.incoming then some d else s.winner, u.rank, u.unique,
    s.collision || u.collision.isSome⟩

/-- The callback and diagnostic payloads are part of the projection. -/
theorem effects (prior : Mir.Rank) (weak lld allow extracted earlier fileDemand : Bool) :
    let u := Mir.select prior weak lld allow extracted earlier fileDemand
    u.displaced = (u.incoming && (decide (prior = .weak) ||
      (decide (prior = .undef) && fileDemand))) ∧
    u.queried = (decide (prior = .weak) && weak || decide (prior = .strong) && !weak && allow) ∧
    u.collision = (if prior = .strong ∧ !weak ∧ !allow then some false else none) := by
  cases prior <;> cases weak <;> cases earlier <;> cases allow <;> cases fileDemand <;> simp [Mir.select]

theorem step_exact (p : Policy) (b : Binding) (d : Defn) :
    step p (encode p.allow b) d = some (encode p.allow (LinkResolve.bind b d)) := by
  cases b with
  | mk w c =>
    cases w with
    | none =>
      cases h : d.weak <;> simp [guard, step, encode, LinkResolve.bind, rankOf, h, Mir.select]
    | some old =>
      cases h : d.weak <;> cases k : old.weak <;> cases a : p.allow <;>
        simp [guard, step, encode, LinkResolve.bind, rankOf, h, k, a, Mir.select]

def run (p : Policy) (ds : List Defn) := ds.foldlM (step p) initial

/-- In particular, a collision leaves the original strong winner in place.
The first strong takes precedence over any number of earlier weak rows. -/
theorem run_exact (p : Policy) (ds : List Defn) :
    run p ds = some (encode p.allow (spec ds)) := by
  have aux (xs : List Defn) (b : Binding) :
      xs.foldlM (step p) (encode p.allow b) =
        some (encode p.allow (xs.foldl LinkResolve.bind b)) := by
    induction xs generalizing b with
    | nil => rfl
    | cons d xs ih =>
      rw [List.foldlM_cons, step_exact, List.foldl_cons]
      exact ih _
  rw [← resolve_exact]
  simpa [run, initial, encode, rankOf, resolve] using aux ds ⟨none,false⟩

theorem prefix_agreement (p : Policy) (ds : List Defn) :
    run p ds = some (encode p.allow (ds.foldl Prefix.put Prefix.start).result) := by
  rw [prefix_exact, run_exact]

def winner (p : Policy) (i : Input) (k : Nat) : Option Defn :=
  (run p (candidates i k)).bind State.winner

theorem winners (p : Policy) (i : Input) : winner p i = lookup i := by
  funext k
  rw [winner, run_exact, lookup, resolve_exact]
  rfl

theorem ordered_winner {i : Input} {os : List Object}
    (t : i.extraction os) (p : Policy) (k : Nat) (d : Defn) :
    winner p i k = some d ↔ Chosen (ordered os k) d := by
  rw [winners, lookup_ordered t]

/-- Check the collision bits returned by the Rust fold and discharge the
model's strong demands from the same winners. -/
def accepted (p : Policy) (i : Input) : Bool :=
  (surviving i).all (fun d =>
    (run p (candidates i d.key)).any fun s => !s.collision) &&
  ((LinkResolve.select i).flatMap Object.required).all
    (fun r => r.weak || (winner p i r.key).isSome)

theorem accepted_eq (p : Policy) (strict : p.allow = false) (i : Input) :
    accepted p i = valid i := by
  simp [accepted, valid, winners, run_exact, resolve_exact, encode, strict]

theorem accepted_iff (p : Policy) (strict : p.allow = false) (i : Input) :
    accepted p i ↔ ∃ os, i.extraction os ∧ Admissible os := by
  rw [accepted_eq p strict, accepted_exact]

/-- The fields and GC choices from the lifted binder agree with those from
the validating cache, for arbitrary stale rows and arbitrary placements. -/
theorem plan_agreement (p : Policy) (s : Source) (l : Layout) (c : Cache) :
    plan s l (winner p s.input) = plan s l (cached s.input c) := by
  rw [winners, cached_exact]

end LinkBinding
