import LinkMutationOpen
import LinkMutationStage
import LinkMutationPublish
import LinkMutationQueue

/-! Compose the checked call boundaries for nonempty plans.
Observations of operating-system and validator return values are
parameters. The mapping, worker selection and dirty ranges are outputs
of Writes. Discard is a request and may itself fail. A failed timestamp
or publication can follow an actual mutation. -/
namespace LinkPatch.Mutation.Route
open Settlement

structure Services where
  opened : Bool := true
  mapped : Bool := true
  headers : Bool := true
  validated : Bool := true
  lease : Bool := true
  reusable : Bool := true
  untracked : Bool := true
  guardAcquired : Bool := true
  hasName : Bool := true
  renamed : Bool := true
  same : Bool := true
  tracked : Bool := true
  stamped : Bool := true
  published : Bool := true
  digests : Bool := true
  deriving Repr

def Services.moved (s : Services) := s.hasName && s.renamed
def Services.location (s : Services) : Location := if s.moved then .working else .direct

def Services.enter (s : Services) : Option Location := do
  guard s.opened
  guard s.mapped
  guard s.headers
  guard s.validated
  guard s.lease
  guard s.reusable
  guard s.untracked
  guard s.guardAcquired
  if s.moved then guard s.same
  guard s.tracked
  return s.location

theorem grants (s : Services) (loc : Location) :
    s.enter = some loc ↔
    s.opened ∧ s.mapped ∧ s.headers ∧ s.validated ∧ s.lease ∧ s.reusable ∧
    s.untracked ∧ s.guardAcquired ∧ (s.moved → s.same) ∧ s.tracked ∧ s.location = loc := by
  cases m : s.moved <;> simp [Services.enter,guard,m,Option.bind_eq_some_iff]

structure Effect (α : Type) where
  wrote : Option (Location × Bool × α)
  forwarded : Option Ranges
  installed : Option α
  note : Option Ranges
  discard : Bool
  commit : Bool

variable {α : Type}

def refused : Effect α := ⟨none,none,none,none,true,false⟩

def finish (s : Services) (loc : Location) (used : Bool) (output : α) (rs : Ranges) : Effect α :=
  let written := some (loc,used,output)
  if !s.stamped then ⟨written,none,none,none,true,false⟩
  else if !s.published then ⟨written,some rs,none,none,true,false⟩
  else ⟨written,some rs,some output,if s.digests then some rs else none,false,true⟩

def result (s : Services) (used : Bool) (output : α) (rs : Ranges) : Effect α :=
  match s.enter with
  | none => refused
  | some loc => finish s loc used output rs

theorem committed (s : Services) (used : Bool) (output : α) (rs : Ranges) :
    (result s used output rs).commit ↔
    s.enter = some s.location ∧ s.stamped ∧ s.published := by
  unfold result
  cases e : s.enter with
  | none => simp [refused]
  | some loc =>
    have h := (grants s loc).mp e
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
    cases ht : s.stamped <;> cases hp : s.published <;> simp [finish,ht,hp]

def decoded : Option Unit := do
  Open.ready Open.entry Open.image
  Stage.ready Stage.entry Stage.stage
  Commit.ready Commit.commit Commit.fill
  Publish.ready Publish.mode Publish.publish Publish.preserve

theorem controls : decoded = some () := by
  rw [decoded,Open.decoded,Stage.decoded,Commit.decoded,Publish.decoded]
  rfl

/-- A refusal does not evaluate Writes. The stage and commit programs
are linked at the checked call operand for the original map. -/
inductive Path {α : Type} (s : Services) (ops : List α)
    (write : Bool → Field.Buffer → Ranges → Prop) : Effect Field.Buffer → Prop where
  | stopped (paths : decoded = some ()) (work : ops ≠ []) (deny : s.enter = none) :
      Path s ops write refused
  | entered {used out rs loc} (paths : decoded = some ()) (work : ops ≠ [])
      (allow : s.enter = some loc) (writes : write used out rs) :
      Path s ops write (finish s loc used out rs)

abbrev Run (s : Services) (here : Bool) (threads : Nat) (ops : List Copy)
    (sort : List Copy → List Copy) (old : Field.Buffer) :=
  Path s ops (Writes here threads ops sort old)

theorem Path.deterministic {α : Type} {s here threads} {ops : List α}
    {submit fallback sort old x y}
    (l : Path s ops (Execution submit fallback here threads ops sort old) x)
    (r : Path s ops (Execution submit fallback here threads ops sort old) y) : x = y := by
  cases l with
  | stopped _ _ deny =>
    cases r with
    | stopped => rfl
    | entered _ _ allow _ => simp [deny] at allow
  | entered _ _ allow left =>
    cases r with
    | stopped _ _ deny => simp [deny] at allow
    | entered _ _ also right =>
      cases Option.some.inj (allow.symm.trans also)
      obtain ⟨rfl,rfl,rfl⟩ := Execution.unique left right
      rfl

theorem deterministic {s here threads ops sort old x y}
    (l : Run s here threads ops sort old x) (r : Run s here threads ops sort old y) : x = y :=
  Path.deterministic l r

theorem Path.execute {α : Type} {ops : List α} {write : Bool → Field.Buffer → Ranges → Prop} {used out rs}
    (s : Services) (nonempty : ops ≠ []) (writes : write used out rs) :
    Path s ops write (result s used out rs) := by
  unfold result
  cases h : s.enter with
  | none => exact .stopped controls nonempty h
  | some loc => exact .entered controls nonempty h writes

theorem execute {here threads ops sort old used out rs} (s : Services) (nonempty : ops ≠ [])
    (writes : Writes here threads ops sort old used out rs) :
    Run s here threads ops sort old (result s used out rs) :=
  Path.execute s nonempty writes

end LinkPatch.Mutation.Route
#print axioms LinkPatch.Mutation.Route.grants
#print axioms LinkPatch.Mutation.Route.committed
#print axioms LinkPatch.Mutation.Route.deterministic
