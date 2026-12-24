import GlobalProgress

/-! Local proof rules for the value traces of both resolvers.
The two destinations of a question must agree with the compiled
case labels, including the default of an Option test. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
variable {α : Type} {m : Machine α} {k y n : Nat} {f g : Tests → List α}

def Delivers (m : Machine α) (i : Nat) (f : Tests → List α) :=
  ∀ q : Tests, Trace m q.ask i (f q)

theorem finish (m : Machine α) (k : Nat) (here : m k = some ([], .ret) := by rfl) :
    Delivers m k (fun _ => []) :=
  fun _ => .done here

theorem emit (i : Nat) (events : List α) (tail : Delivers m k f)
    (here : m i = some (events,.jump k) := by rfl) :
    Delivers m i (fun q => events ++ f q) :=
  fun q => .step here rfl (tail q)

variable [DecidableEq α]

def matchesTest (m : Machine α) (events : List α) (i : Nat) (t : Test) (y n : Nat) : Bool :=
  match m i,question t with
  | some (emitted,.switch test arms other),.branch a b =>
    emitted == events && t == test && (arms.lookup a).or other == some y && (arms.lookup b).or other == some n
  | _,_ => false

theorem after (i : Nat) (events : List α) (t : Test) (yes : Delivers m y f) (no : Delivers m n g)
    (ok : matchesTest m events i t y n := by decide +kernel) :
    Delivers m i (fun q => events ++ if q.answer t then f q else g q) := by
  unfold matchesTest at ok
  split at ok
  · rename_i emitted test arms other a b here prompt
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨same,rfl⟩,pos⟩,neg⟩ := ok
    subst emitted
    intro q
    change Trace m q.ask i (events ++ if q.answer t then f q else g q)
    cases h : q.answer t with
    | false =>
      have step : successor q.ask (.switch t arms other) = some n := by
        simpa [successor,Tests.ask,prompt,h] using neg
      exact .step here step (no q)
    | true =>
      have step : successor q.ask (.switch t arms other) = some y := by
        simpa [successor,Tests.ask,prompt,h] using pos
      exact .step here step (yes q)
  · contradiction

theorem choose (i : Nat) (t : Test) (yes : Delivers m y f) (no : Delivers m n g)
    (ok : matchesTest m [] i t y n := by decide +kernel) :
    Delivers m i (fun q => if q.answer t then f q else g q) :=
  after i [] t yes no ok

/-- A question whose answer does not matter. -/
theorem either (i : Nat) (events : List α) (t : Test) (next : Delivers m y f)
    (ok : matchesTest m events i t y y := by decide +kernel) : Delivers m i (fun q => events ++ f q) :=
  fun q => by simpa using after i events t next next ok q

end GlobalEffects
