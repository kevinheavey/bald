import RelrRawHistory

/-!
For an arbitrary finite sequence, compare files to independent builds
and compare the entire sequence of loader observations to a prediction
that consumes only the revisions and the publication decisions.
-/
namespace Relr.Elf.Raw

open Mixed

def Snapshot.sound (s : Snapshot) := inspect s.file s.inputs true = .ok s.view

def Snapshot.agrees (s : Snapshot) (strict : Bool) (file : ByteArray) :=
  ∃ u, inspect file s.inputs strict = .ok u ∧ Valid file s.inputs u ∧
    ∀ bias₁ bias₂ xs ys, xs.Perm s.view.image.ops → ys.Perm u.image.ops →
      observations s.file s.view bias₁ xs = observations file u bias₂ ys

variable {g : Candidate} {s : Snapshot} {prior : Option Snapshot}
  {ev : Event} {es : List Event} {ss : List Snapshot}

/-- Every reference, even one with a different physical order or no
packed table, agrees with the published snapshot. -/
theorem agrees {strict : Bool} {b : ByteArray} {u : View}
    (ok : s.sound) (ref : inspect b s.inputs strict = .ok u) : s.agrees strict b :=
  ⟨u, ref, valid ref, fun i j _ _ hx hy =>
    (compare (valid ok) (valid ref) i j hx hy).mpr rfl⟩

theorem references {refs : List (Bool × ByteArray)} (ok : s.sound)
    (done : checkReferences s.inputs refs = .ok ()) :
    ∀ pair ∈ refs, s.agrees pair.1 pair.2 := by
  induction refs with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨strict,b⟩ := pair
    cases h : inspect b s.inputs strict with
    | error reason => simp [checkReferences,h] at done
    | ok v =>
      simp only [checkReferences,h] at done
      rw [List.forall_mem_cons]
      exact ⟨agrees ok h, ih done⟩

structure Published (g : Candidate) (s : Snapshot) : Prop where
  file : s.file = g.file
  inputs : s.inputs = g.inputs
  checked : s.sound
  fresh : s.agrees true g.fresh
  extra : ∀ pair ∈ g.extra, s.agrees pair.1 pair.2

theorem published (ok : publish g = .ok s) : Published g s := by
  unfold publish at ok
  cases h : inspect g.file g.inputs true with
  | error _ => rw [h] at ok; contradiction
  | ok v =>
    simp only [h] at ok
    cases rest : checkReferences g.inputs ((true, g.fresh) :: g.extra) with
    | error _ => rw [rest] at ok; contradiction
    | ok x =>
      cases x
      simp only [rest] at ok
      cases ok
      have checked := references (s := ⟨g.file,g.inputs,v⟩) h rest
      rw [List.forall_mem_cons] at checked
      exact ⟨rfl, rfl, h, checked.1, checked.2⟩

/-- Refusals before the first publication cannot pass. Afterward the
checkpoint is unchanged exactly when the observed bytes are identical. -/
theorem refusal {b : ByteArray} :
    step prior (.refuse b) = .ok s ↔ prior = some s ∧ b = s.file := by
  cases prior with
  | none => simp [step]
  | some prev =>
    simp only [step, Option.some.injEq]
    split
    · rename_i eq
      simp only [Except.ok.injEq]
      exact ⟨fun h => ⟨h, h ▸ (identical_iff _ _).mp eq⟩, And.left⟩
    · rename_i diff
      constructor
      · intro h; contradiction
      · rintro ⟨rfl, h⟩; exact (diff ((identical_iff _ _).mpr h)).elim

def safe (prior : Option Snapshot) := ∀ s, prior = some s → s.sound

def Transition (prior : Option Snapshot) (ev : Event) (s : Snapshot) : Prop :=
  match ev with
  | .publish g => Published g s
  | .refuse b => prior = some s ∧ b = s.file

inductive Trace : Option Snapshot → List Event → List Snapshot → Prop
  | nil (prior : Option Snapshot) : Trace prior [] []
  | cons {prior : Option Snapshot} {ev : Event} {s : Snapshot} {es : List Event} {ss : List Snapshot} : Transition prior ev s → s.sound → Trace (some s) es ss →
      Trace prior (ev :: es) (s :: ss)

/-- A streaming check with an explicit starting checkpoint has the
same result as running the entire file sequence at once. -/
theorem split_run {left right : List Event} {before : List Snapshot}
    (first : run prior left = .ok before) :
    run prior (left ++ right) =
      (match run (before.getLast?.or prior) right with
       | .ok suffix => .ok (before ++ suffix)
       | .error reason => .error reason) := by
  induction left generalizing prior before with
  | nil =>
    simp only [run,Except.ok.injEq] at first
    subst before
    simp only [List.nil_append,List.getLast?_nil,Option.none_or]
    cases run prior right <;> rfl
  | cons e es ih =>
    cases hs : step prior e with
    | error _ => simp [run,hs] at first
    | ok next =>
      cases ht : run (some next) es with
      | error _ => simp [run,hs,ht] at first
      | ok suffix =>
        simp only [run,hs,ht,Except.ok.injEq] at first
        subst before
        simp only [List.cons_append,run,hs]
        erw [ih ht]
        cases suffix with
        | nil =>
          simp only [List.getLast?_nil,List.getLast?_singleton,Option.or]
          cases run (some next) right <;> rfl
        | cons x xs =>
          simp only [List.getLast?_cons_cons,List.cons_append]
          have last : ∃ v, (x :: xs).getLast? = some v := by
            exact ⟨(x :: xs).getLast (by simp), List.getLast?_eq_some_getLast (by simp)⟩
          obtain ⟨v,hv⟩ := last
          rw [hv]
          simp only [Option.or]
          cases run (some v) right <;> rfl

theorem trace (ready : safe prior) (ok : run prior es = .ok ss) : Trace prior es ss := by
  induction es generalizing prior ss with
  | nil =>
    simp only [run,Except.ok.injEq] at ok
    subst ss
    exact .nil _
  | cons e es ih =>
    cases hs : step prior e with
    | error _ => simp [run,hs] at ok
    | ok next =>
      have h : Transition prior e next ∧ next.sound := by
        cases e with
        | publish g => exact ⟨published hs,(published hs).checked⟩
        | refuse b => exact ⟨refusal.mp hs, ready next (refusal.mp hs).1⟩
      cases ht : run (some next) es with
      | error _ => simp [run,hs,ht] at ok
      | ok suffix =>
        simp only [run,hs,ht,Except.ok.injEq] at ok
        subst ss
        exact .cons h.1 h.2 (ih (fun s same => (Option.some.inj same) ▸ h.2) ht)

end Relr.Elf.Raw

namespace Relr.Elf.Raw

open Mixed

/-- Keep just the new ET_REL inputs, or the decision to keep the previous
file. No ET_DYN file, route tag or physical field contributes to this data. -/
def revision : Event → Option (List ByteArray)
  | .publish g => some g.inputs
  | .refuse _ => none

def forecast : Option (List Observation) → List (Option (List ByteArray)) →
    Except String (List (List Observation))
  | _, [] => .ok []
  | prev, change :: more =>
    let outcome := match change with
      | some inputs => prediction inputs
      | none => match prev with
        | some out => .ok out
        | none => .error "refusal before initial image"
    match outcome with
    | .error reason => .error reason
    | .ok obs =>
      match forecast (some obs) more with
      | .error reason => .error reason
      | .ok tail => .ok (obs :: tail)

variable {prior : Option Snapshot} {es : List Event} {ss : List Snapshot}

theorem Trace.forecast_exact (t : Trace prior es ss) :
    forecast (prior.map (fun s => s.view.out)) (es.map revision) = .ok (ss.map fun s => s.view.out) := by
  induction t with
  | nil => rfl
  | @cons prev ev s es ss step ok _ ih =>
    have pred := predict ok
    simp only [Option.map] at ih
    cases ev with
    | publish g =>
      have input := (show Published g s from step).inputs
      rw [input] at pred
      simp only [List.map_cons,revision,forecast,pred,ih]
    | refuse b =>
      have before := (show prev = some s ∧ b = s.file from step).1
      simp only [before,Option.map,List.map_cons,revision,forecast,ih]

theorem Trace.states (t : Trace prior es ss) :
    ss.length = es.length ∧ ∀ s ∈ ss, Valid s.file s.inputs s.view := by
  induction t with
  | nil => simp
  | cons _ ok _ ih =>
    rw [List.length_cons,List.length_cons,ih.1,List.forall_mem_cons]
    exact ⟨rfl,valid ok,ih.2⟩

/-- The run can load a repeated snapshot with a new order and bias.
The observer can choose both after seeing the whole checkpoint. -/
structure Schedule where
  bias : Nat → Snapshot → Nat
  order : Nat → Snapshot → List Action
  perm : ∀ i s, (order i s).Perm s.view.image.ops

def replay (schedule : Schedule) : Nat → List Snapshot → List (List Observation)
  | _, [] => []
  | i, s :: rest =>
    observations s.file s.view (schedule.bias i s) (schedule.order i s) :: replay schedule (i+1) rest

theorem Trace.replayed (t : Trace prior es ss) (schedule : Schedule) (i : Nat) :
    replay schedule i ss = ss.map fun s => s.view.out := by
  induction t generalizing i with
  | nil => rfl
  | @cons _ _ s _ _ _ ok _ ih =>
    rw [replay,List.map_cons,ih,((valid ok).loadedAt _ _ (schedule.perm i s)).1]

theorem history (ok : run none es = .ok ss) :
    Trace none es ss ∧ ss.length = es.length ∧ (∀ s ∈ ss, Valid s.file s.inputs s.view) ∧
      ∀ schedule, forecast none (es.map revision) = .ok (replay schedule 0 ss) := by
  have t := trace (by simp [safe]) ok
  exact ⟨t,t.states.1,t.states.2,fun schedule => by rw [t.replayed]; exact t.forecast_exact⟩

/-- Two accepted histories have indistinguishable loader observations
exactly when the independent revisions and decisions predict the same
observation sequence. This includes different sequences of byte edits. -/
theorem equivalent {other : List Event} {rs : List Snapshot}
    (a : run none es = .ok ss) (b : run none other = .ok rs) (x y : Schedule) :
    replay x 0 ss = replay y 0 rs ↔
      forecast none (es.map revision) = forecast none (other.map revision) := by
  rw [(history a).2.2.2 x, (history b).2.2.2 y, Except.ok.injEq]

theorem same_revisions {other : List Event} {rs : List Snapshot}
    (a : run none es = .ok ss) (b : run none other = .ok rs)
    (same : es.map revision = other.map revision) (x y : Schedule) :
    replay x 0 ss = replay y 0 rs := (equivalent a b x y).mpr (by rw [same])

end Relr.Elf.Raw
