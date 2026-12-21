import LinkPlan

namespace LinkPlan
open LinkLayout

structure Output where
  layout : Layout
  image : Image

/-- Require a real placement for every owner and winner. A symbolic
use can lack a winner only for weak undefined. No key means the
literal byte or an explicit zero symbol operand, with no lookup. -/
def covers (s : Source) (l : Layout) (r : Resolve) : Bool :=
  let ids := l.map Base.id
  decide ids.Nodup && (sites s r).all fun a =>
    ids.contains a.owner && match a.key with
      | none => !a.weakUndef
      | some k => a.kind != .literal &&
          match r k with
          | some d => ids.contains d.sectionId
          | none => a.weakUndef && LinkResolve.weakOnly s.input k

def covered (s : Source) (l : Layout) := covers s l (oracle s.input)

/-- Correctness of a result relative to the independent binding rule.
Every selected ordinary byte also appears as a field. -/
structure Correct (s : Source) (out : Output) : Prop where
  resolved : LinkResolve.Sound s.input
  placed : covered s out.layout
  valid : Valid out.image
  fields : out.image.fields = plan s out.layout (oracle s.input)

def observations (out : Output) := out.image.fields.map (observe out.image)

def expected (s : Source) :=
  (sites s (oracle s.input)).map fun a => a.addend % modulus

variable {s : Source} {x y : Output}

/-- A missing live target requires both a weak slot and no strong
declaration of this name anywhere in the selected input. -/
theorem Correct.missing (h : Correct s x) {a : Site} {k : Nat}
    (mem : a ∈ sites s (oracle s.input)) (named : a.key = some k)
    (absent : oracle s.input k = none) :
    a.weakUndef ∧ ⟨k,false⟩ ∉ (LinkResolve.select s.input).flatMap LinkResolve.Object.refs := by
  have placement := (Bool.and_eq_true _ _).mp h.placed
  have target := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp placement.2 a mem)).2
  rw [named] at target
  simpa [absent,LinkResolve.weakOnly] using ((Bool.and_eq_true _ _).mp target).2

theorem Correct.observations_eq (h : Correct s x) :
    observations x = expected s := by
  unfold observations
  have eq := List.map_congr_left (fun f hf => observe_ok h.valid hf)
  rw [eq, h.fields, plan, List.map_map]
  rfl

theorem Correct.field (h : Correct s x) {a : Site} (mem : a ∈ sites s (oracle s.input)) :
    place x.layout (oracle s.input) a ∈ x.image.fields := by
  rw [h.fields]
  exact List.mem_map_of_mem mem

/-- A caller observes the current winner, including when the containing
object is unchanged. Check the machine destination, before normalization. -/
theorem Correct.call (h : Correct s x) {a : Site} {d : LinkResolve.Defn}
    (mem : a ∈ sites s (oracle s.input)) (kind : a.kind = .pc32 ∨ a.kind = .plt32)
    (add : a.addend = -4) (winner : a.key.bind (oracle s.input) = some d) :
    destination x.image (place x.layout (oracle s.input) a) = target x.layout d := by
  rw [call_ok h.valid (h.field mem) kind add]
  rcases kind with pc | pc <;> simp [place, winner, targetFor, pc, Kind.isSize]

theorem Correct.pointer (h : Correct s x) {a : Site} {d : LinkResolve.Defn}
    (mem : a ∈ sites s (oracle s.input)) (kind : a.kind = .abs64)
    (add : a.addend = 0) (winner : a.key.bind (oracle s.input) = some d) :
    Relr.value (Relr.Store.read x.image.bytes
      (place x.layout (oracle s.input) a).file 8) = target x.layout d := by
  rw [pointer_ok h.valid (h.field mem) kind add]
  simp [place, winner, targetFor, kind, Kind.isSize]

theorem equivalent (hx : Correct s x) (hy : Correct s y) :
    observations x = observations y := hx.observations_eq.trans hy.observations_eq.symm

structure State where
  out : Output
  cache : Cache

structure Revision where
  source : Source
  proposed : Layout
  size : Nat
  fallback : Layout
  fullSize : Nat
  reuse : Bool
  external : Cache

inductive Route where
  | patch | full | refused
  deriving Repr, DecidableEq

def patch (st : State) (j : Revision) : Option Output := do
  let c := j.external ++ st.cache
  let fs := plan j.source j.proposed (cached j.source.input c)
  guard (covered j.source j.proposed)
  let image ← repair st.out.image j.size fs
  return ⟨j.proposed,image⟩

def rebuild (s : Source) (l : Layout) (size : Nat) : Option Output := do
  guard (covered s l)
  let image ← LinkLayout.fresh size (plan s l (oracle s.input))
  return ⟨l,image⟩

def step (st : State) (j : Revision) : Route × State :=
  if LinkResolve.valid j.source.input then
    let next := update j.source (j.external ++ st.cache)
    match (if j.reuse then patch st j else none) with
    | some out => (.patch, ⟨out,next⟩)
    | none =>
      match rebuild j.source j.fallback j.fullSize with
      | some out => (.full, ⟨out,next⟩)
      | none => (.refused,st)
  else (.refused,st)

theorem patch_exact (st : State) (j : Revision) :
    (patch st j).isSome = (rebuild j.source j.proposed j.size).isSome := by
  simp only [patch, rebuild, cache_independent, Option.bind_eq_bind, Option.pure_def]
  cases h : covered j.source j.proposed <;> simp [guard, failure]
  generalize plan _ _ _ = fs
  unfold repair LinkLayout.fresh publish
  split <;> rfl

theorem rebuild_correct {l : Layout} {n : Nat}
    (good : LinkResolve.Sound s.input) (ok : rebuild s l n = some x) : Correct s x := by
  cases h : covered s l with
  | false => simp [rebuild,h,guard, failure] at ok
  | true =>
    simp [rebuild,h,guard] at ok
    cases e : LinkLayout.fresh n (plan s l (oracle s.input)) with
    | none => simp [e] at ok
    | some i =>
      simp [e] at ok
      subst x
      exact ⟨good, h, (fresh_correct e).1, (fresh_correct e).2.1⟩

theorem patch_correct {st : State} {j : Revision}
    (good : LinkResolve.Sound j.source.input) (ok : patch st j = some x) :
    Correct j.source x := by
  cases h : covered j.source j.proposed with
  | false => simp [patch,h,guard, failure] at ok
  | true =>
    simp [patch,cache_independent,h,guard] at ok
    cases e : repair st.out.image j.size (plan j.source j.proposed (oracle j.source.input)) with
    | none => simp [e] at ok
    | some i =>
      simp [e] at ok
      subst x
      exact ⟨good, h, (repair_correct e).1, (repair_correct e).2.1⟩

/-- A failed preflight retries a fresh placement. Refusal preserves the
entire state, and is possible only for unresolved input or an inadmissible
full placement. Arbitrary cached data may be supplied at every step. -/
def Decision (st : State) (j : Revision) (r : Route) (next : State) : Prop :=
  match r with
  | .refused => next = st ∧ (¬LinkResolve.Sound j.source.input ∨
      rebuild j.source j.fallback j.fullSize = none)
  | .patch | .full => Correct j.source next.out ∧
      (∀ row ∈ next.cache, usable j.source.input row.key row) ∧
      ∀ l n o, rebuild j.source l n = some o → observations next.out = observations o

theorem step_exact (st : State) (j : Revision) :
    Decision st j (step st j).1 (step st j).2 := by
  unfold step
  split
  · rename_i v
    have good := (LinkResolve.valid_exact _).mp v
    have done : ∀ o, Correct j.source o →
        ∀ l n p, rebuild j.source l n = some p → observations o = observations p :=
      fun _ h _ _ _ ok => equivalent h (rebuild_correct good ok)
    split
    · rename_i o h
      have ok : patch st j = some o := by split at h <;> simp_all only [reduceCtorEq]
      have c := patch_correct good ok
      exact ⟨c, updated _ _, done o c⟩
    · split
      · rename_i o ok
        have c := rebuild_correct good ok
        exact ⟨c, updated _ _, done o c⟩
      · rename_i denied
        exact ⟨rfl, .inr denied⟩
  · rename_i invalid
    exact ⟨rfl, .inl (fun sound => invalid ((LinkResolve.valid_exact _).mpr sound))⟩

def run : State → List Revision → List (Route × State)
  | _, [] => []
  | st, j :: js => step st j :: run (step st j).2 js

inductive History : State → List Revision → List (Route × State) → Prop
  | nil (st) : History st [] []
  | cons {st j r next js log} :
      Decision st j r next → History next js log → History st (j :: js) ((r,next) :: log)

theorem all_revisions (init : State) (jobs : List Revision) :
    History init jobs (run init jobs) := by
  induction jobs generalizing init with
  | nil => exact .nil _
  | cons j js ih => exact .cons (step_exact init j) (ih _)

end LinkPlan
