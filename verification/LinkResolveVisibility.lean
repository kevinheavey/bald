import LinkResolveCorrect
import LinkResolveArchive

namespace LinkResolve

/-!
LLD-style binding for ordinary data and functions defined by an output.
Visibility, script exclusions and dynamic list matching are supplied facts
about a *selected* symbol. Ordinary preemptible definitions are looked up
by name in the preceding loader scope.
-/

inductive Visibility where
  | ordinary | internal | hidden | protectedVis
  deriving Repr, DecidableEq

inductive Symbolic where
  | off | functions | all | nonWeak | nonWeakFunctions
  deriving Repr, DecidableEq

structure Policy where
  shared : Bool
  mode : Symbolic
  listSymbolic : Bool
  dataDynamic : Bool
  deriving Repr, DecidableEq

structure Attributes where
  visibility : Visibility
  excluded : Bool
  listed : Bool
  function : Bool
  deriving Repr, DecidableEq

def preemptible (p : Policy) (a : Attributes) (d : Defn) : Bool :=
  p.shared && a.visibility == .ordinary && !a.excluded &&
  ((p.mode == .off && !p.listSymbolic) ||
   (!p.listSymbolic && (p.mode == .functions || p.mode == .nonWeakFunctions) &&
     !a.function) ||
   (p.dataDynamic && !a.function) || a.listed ||
   (!p.listSymbolic && (p.mode == .nonWeak || p.mode == .nonWeakFunctions) && d.weak))

def Interposable (p : Policy) (a : Attributes) (d : Defn) : Prop :=
  p.shared = true ∧ a.visibility = .ordinary ∧ a.excluded = false ∧
    (a.listed = true ∨ (p.dataDynamic = true ∧ a.function = false) ∨
     (p.listSymbolic = false ∧
       match p.mode with
       | .off => True
       | .all => False
       | .functions => a.function = false
       | .nonWeak => d.weak = true
       | .nonWeakFunctions => a.function = false ∨ d.weak = true))

theorem preemptible_exact (p : Policy) (a : Attributes) (d : Defn) :
    preemptible p a d = true ↔ Interposable p a d := by
  cases mode : p.mode <;> cases dyn : p.listSymbolic <;>
    simp [preemptible, Interposable, mode, dyn, or_left_comm, or_comm, or_assoc, and_assoc]

structure Slot where
  localValue : Nat
  byName : Bool
  deriving DecidableEq, Repr

def slot (p : Policy) (a : Attributes) (d : Defn) : Slot :=
  ⟨d.value, preemptible p a d⟩

/-- The first applicable earlier definition in the lookup scope, or none. -/
def Slot.read (s : Slot) (earlier : Option Nat) : Nat :=
  if s.byName then earlier.getD s.localValue else s.localValue

/-- Even an unchanged local address is not sufficient to reuse a binding:
a visibility or policy change may require a different relocation. -/
theorem slot_reuse_exact (p q : Policy) (a b : Attributes) (d e : Defn) :
    (∀ earlier, (slot p a d).read earlier = (slot q b e).read earlier) ↔
    d.value = e.value ∧ (Interposable p a d ↔ Interposable q b e) := by
  rw [← preemptible_exact, ← preemptible_exact]
  simp only [Slot.read, slot]
  constructor
  · intro h
    have localEq := h none
    have other := h (some (d.value + 1))
    cases u : preemptible p a d <;> cases v : preemptible q b e <;>
      simp [u, v] at localEq other ⊢ <;> omega
  · rintro ⟨h, eq⟩
    by_cases u : preemptible p a d = true <;> by_cases v : preemptible q b e = true <;> simp_all

def bound (p : Policy) (a : Attributes) (i : Input) (k : Nat) (earlier : Option Nat) :
    Option Nat :=
  (lookup i k).map fun d => (slot p a d).read earlier

theorem bound_exact (p : Policy) (a : Attributes) (i : Input) (k : Nat)
    (earlier : Option Nat) (value : Nat) :
    bound p a i k earlier = some value ↔
    ∃ d, ((strong (candidates i k)).head?.or (candidates i k).head?) = some d ∧
      ((Interposable p a d ∧ earlier.getD d.value = value) ∨
       (¬Interposable p a d ∧ d.value = value)) := by
  simp only [bound, lookup_exact, Option.map_eq_some_iff, slot, Slot.read, ← preemptible_exact]
  apply exists_congr
  intro d
  by_cases h : preemptible p a d = true <;> simp [h]

end LinkResolve
