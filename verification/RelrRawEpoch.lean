import RelrRawTrace

/-!
A failed publication can either retain the exact previous image or remove
the path. After removal no observations are possible until a new image is
published. The next image must be checked independently of the old epoch.
-/
namespace Relr.Elf.Raw

inductive Change where
  | attempt (event : Event)
  | withdraw (existsOnDisk : Bool)

def advance (prior : Option Snapshot) : Change → Except String (Option Snapshot)
  | .attempt e =>
    match step prior e with
    | .error reason => .error reason
    | .ok s => .ok (some s)
  | .withdraw visible =>
    match prior with
    | none => .error "withdrawal before initial image"
    | some _ =>
      if visible then .error "withdrawal left published file" else .ok none

def sequence : Option Snapshot → List Change → Except String (List (Option Snapshot))
  | _, [] => .ok []
  | prior, c :: cs =>
    match advance prior c with
    | .error reason => .error reason
    | .ok next =>
      match sequence next cs with
      | .error reason => .error reason
      | .ok rest => .ok (next :: rest)

variable {prior next : Option Snapshot} {c : Change} {cs : List Change}
  {ss : List (Option Snapshot)} {visible : Bool}

theorem withdrawn :
    advance prior (.withdraw visible) = .ok next ↔ prior.isSome ∧ !visible ∧ next = none := by
  cases prior <;> cases visible <;> simp [advance,eq_comm]

theorem orphan {b : ByteArray} :
    advance none (.attempt (.refuse b)) = .error "refusal before initial image" := rfl

theorem advance_exact (ready : safe prior) (ok : advance prior c = .ok next) :
    safe next ∧
    match c with
    | .attempt e => ∃ s, next = some s ∧ Transition prior e s
    | .withdraw b => prior.isSome ∧ !b ∧ next = none := by
  cases c with
  | withdraw b =>
    have w := withdrawn.mp ok
    exact ⟨by rw [w.2.2]; simp [safe], w⟩
  | attempt e =>
    cases hs : step prior e with
    | error _ => simp [advance,hs] at ok
    | ok s =>
      simp only [advance,hs, Except.ok.injEq] at ok
      subst next
      have h : Transition prior e s ∧ s.sound := by
        cases e with
        | publish g => exact ⟨published hs,(published hs).checked⟩
        | refuse b => exact ⟨refusal.mp hs, ready s (refusal.mp hs).1⟩
      exact ⟨fun x eq => (Option.some.inj eq) ▸ h.2, s, rfl, h.1⟩

/-- A withdrawal forgets the earlier checkpoint. Running the suffix
directly from empty state gives exactly the remaining result. -/
theorem after_withdrawal (latest : Snapshot) (more : List Change) :
    sequence (some latest) (.withdraw false :: more) =
      (match sequence none more with
       | .error reason => .error reason
       | .ok rest => .ok (none :: rest)) := rfl


/-- This description omits every linked byte, the filesystem witness and
all reference builds. A retained file is observed again. A withdrawn
file leaves a gap in the sequence. -/
inductive Decision where
  | publish (inputs : List ByteArray)
  | retain
  | withdraw

def decision : Change → Decision
  | .attempt (.publish g) => .publish g.inputs
  | .attempt (.refuse _) => .retain
  | .withdraw _ => .withdraw

abbrev Output := Option (List Observation)

def expect (prior : Output) : Decision → Except String Output
  | .publish inputs =>
    match prediction inputs with
    | .error reason => .error reason
    | .ok values => .ok (some values)
  | .retain => if prior.isSome then .ok prior else .error "refusal before initial image"
  | .withdraw => if prior.isSome then .ok none else .error "withdrawal before initial image"

def expected : Output → List Decision → Except String (List Output)
  | _, [] => .ok []
  | prev, d :: ds =>
    match expect prev d with
    | .error reason => .error reason
    | .ok next =>
      match expected next ds with
      | .error reason => .error reason
      | .ok rest => .ok (next :: rest)

def output (s : Option Snapshot) : Output := s.map fun current => current.view.out

theorem expect_exact (ready : safe prior) (ok : advance prior c = .ok next) :
    expect (output prior) (decision c) = .ok (output next) := by
  obtain ⟨_, tr⟩ := advance_exact ready ok
  cases c with
  | withdraw b =>
    obtain ⟨existsPrior, _, rfl⟩ := tr
    cases prior <;> simp_all [output, decision, expect]
  | attempt e =>
    obtain ⟨current, rfl, event⟩ := tr
    cases e with
    | publish g =>
      have pub : Published g current := event
      have predicted := predict pub.checked
      rw [pub.inputs] at predicted
      simp [decision, expect, predicted, output]
    | refuse b =>
      have before : prior = some current := event.1
      rw [before]
      rfl

def observeSequence (schedule : Schedule) : Nat → List (Option Snapshot) → List Output
  | _, [] => []
  | i, state :: rest =>
    let sample := state.map fun s =>
      observations s.file s.view (schedule.bias i s) (schedule.order i s)
    sample :: observeSequence schedule (i+1) rest

theorem checked_sequence (ready : safe prior) (ok : sequence prior cs = .ok ss) :
    ss.length = cs.length ∧ (∀ state ∈ ss, safe state) ∧
      expected (output prior) (cs.map decision) = .ok (ss.map output) := by
  induction cs generalizing prior ss with
  | nil =>
    simp only [sequence,Except.ok.injEq] at ok
    subst ss
    simp [expected]
  | cons c cs ih =>
    cases h : advance prior c with
    | error _ => simp [sequence,h] at ok
    | ok next =>
      cases tail : sequence next cs with
      | error _ => simp [sequence,h,tail] at ok
      | ok suffix =>
        simp only [sequence,h,tail,Except.ok.injEq] at ok
        subst ss
        have safeNext := (advance_exact ready h).1
        obtain ⟨len,rest,pred⟩ := ih safeNext tail
        rw [List.length_cons, List.length_cons, len, List.forall_mem_cons]
        refine ⟨rfl, ⟨safeNext,rest⟩, ?_⟩
        simp only [List.map_cons,expected, expect_exact ready h,pred]

private theorem load_sequence (ready : ∀ state ∈ ss, safe state)
    (schedule : Schedule) (i : Nat) : observeSequence schedule i ss = ss.map output := by
  induction ss generalizing i with
  | nil => rfl
  | cons state rest ih =>
    rw [List.forall_mem_cons] at ready
    simp only [observeSequence,List.map_cons,ih ready.2]
    cases state with
    | none => rfl
    | some s =>
      simp only [Option.map, output, ((valid (ready.1 s rfl)).loadedAt _ _ (schedule.perm i s)).1]

/-- Any number of failed links can be interleaved with new revisions
and changes of publication policy. Two independently scheduled sequences
with the same decisions and new inputs have the same full observations. -/
theorem epochs (ok : sequence none cs = .ok ss) (schedule : Schedule) :
    expected none (cs.map decision) = .ok (observeSequence schedule 0 ss) := by
  obtain ⟨_,ready,pred⟩ := checked_sequence (by simp [safe]) ok
  rw [load_sequence ready]
  exact pred

theorem same_decisions {more : List Change} {rs : List (Option Snapshot)}
    (a : sequence none cs = .ok ss) (b : sequence none more = .ok rs)
    (same : cs.map decision = more.map decision) (x y : Schedule) :
    observeSequence x 0 ss = observeSequence y 0 rs := by
  have first := epochs a x
  rw [same, epochs b y] at first
  exact (Except.ok.inj first).symm

end Relr.Elf.Raw
