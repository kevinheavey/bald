namespace LinkMapped

structure Services where
  required : Bool
  staged : Bool
  published : Bool
  saved : Bool

def install (s : Services) (written : Bool) :=
  written && (!s.required || s.staged) && s.published

def recorded (s : Services) (written : Bool) :=
  install s written && s.staged && s.saved

def success (s : Services) (written : Bool) :=
  install s written && (!s.required || recorded s written)

inductive Event where
  | spawn | write | join | stage | publish | cancel | failure | save
  | clear | stamp | unpublished | ok | discard
  deriving DecidableEq, Repr

-- The expected decisions are compared with every outcome of the Aeneas graph.
def mir (s : Services) (parallel written : Bool) : List Event :=
  let bb30 : List Event := .discard :: []
  let bb17 : List Event := .failure :: bb30
  let bb15 : List Event := .cancel :: bb17
  let bb27 : List Event := .ok :: []
  let bb26 : List Event := (if s.staged && s.saved then .stamp else .unpublished) :: bb27
  let bb25 : List Event := .clear :: bb26
  let bb24 : List Event := .failure :: bb30
  let bb22 : List Event := if s.saved then bb25 else bb24
  let bb21 : List Event := if s.required then bb22 else bb25
  let bb20 : List Event := (if s.staged then .save else .cancel) :: bb21
  let bb13 : List Event := if !s.published then bb15 else bb20
  let bb11 : List Event := .publish :: bb13
  let bb10 : List Event := if !s.staged then bb15 else bb11
  let bb8 : List Event := if s.required then bb10 else bb11
  let bb7 : List Event := if !written then bb15 else bb8
  let bb1 : List Event := .spawn :: .write :: .join :: bb7
  let bb3 : List Event := .stage :: bb7
  let bb2 : List Event := .write :: bb3
  let bb0 : List Event := if parallel then bb1 else bb2
  bb0

def protocol (s : Services) (parallel written : Bool) : List Event :=
  let start : List Event := if parallel then [.spawn,.write,.join] else [.write,.stage]
  let attempted := written && (!s.required || s.staged)
  let publish : List Event := if attempted then [.publish] else []
  let state : Event := if install s written && s.staged then .save else .cancel
  let outcome : List Event := if success s written then
      [.clear,if recorded s written then .stamp else .unpublished,.ok]
    else [.failure,.discard]
  start ++ publish ++ state :: outcome

theorem projection (s : Services) (parallel written : Bool) :
    mir s parallel written = protocol s parallel written := by
  cases s with
  | mk required staged published saved =>
    cases required <;> cases staged <;> cases published <;> cases saved <;>
      cases parallel <;> cases written <;> rfl

/-- The guard's drop action, return value and choice of revision follow
the same branch conditions as the physical publication model. -/
theorem correspondence (s : Services) (parallel written : Bool) :
    let events := mir s parallel written
    events.contains .ok = success s written ∧
      events.contains .stamp = recorded s written ∧
      events.contains .discard = !success s written ∧
      events.contains .publish = (written && (!s.required || s.staged)) := by
  rw [projection]
  cases s with
  | mk required staged published saved =>
    cases required <;> cases staged <;> cases published <;> cases saved <;>
      cases parallel <;> cases written <;> decide

end LinkMapped
