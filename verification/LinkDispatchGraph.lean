import LinkDispatchMir

/-! Validate the normal-return languages independently of Python path enumeration.
The search limit only affects acceptance. Closure is checked even at the limit. -/
namespace LinkDispatch.Graph

structure Block (E : Type) where
  events : List E
  returns : Bool
  edges : List (Nat × List E)

abbrev Code (E : Type) := List (Nat × Block E)
abbrev State (E : Type) := Nat × List E

variable {E : Type}

def next (g : Code E) (s : State E) : List (State E) :=
  match g.lookup s.1 with
  | none => []
  | some b => b.edges.map fun (pc, t) => (pc, s.2 ++ b.events ++ t)

def finish (g : Code E) (s : State E) : List (List E) :=
  match g.lookup s.1 with
  | none => []
  | some b => if b.returns then [s.2 ++ b.events] else []

inductive Reach (g : Code E) : State E → Prop
  | start : Reach g (0, [])
  | step {s t} : Reach g s → t ∈ next g s → Reach g t

variable [DecidableEq E]

def search (g : Code E) : Nat → List (State E) → List (State E) → List (State E)
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, s :: rest =>
    if s ∈ seen then search g n seen rest
    else search g n (s :: seen) (next g s ++ rest)

theorem sound (g : Code E) (fuel : Nat) (seen todo : List (State E))
    (hs : ∀ s ∈ seen, Reach g s) (ht : ∀ s ∈ todo, Reach g s) :
    ∀ s ∈ search g fuel seen todo, Reach g s := by
  induction fuel generalizing seen todo with
  | zero => exact hs
  | succ n ih =>
    cases todo with
    | nil => exact hs
    | cons s rest =>
      simp only [List.mem_cons, forall_eq_or_imp] at ht
      rw [search]
      split
      · exact ih seen rest hs ht.2
      · apply ih
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨ht.1, hs⟩
        · intro t mem
          rcases List.mem_append.mp mem with edge | tail
          · exact .step ht.1 edge
          · exact ht.2 t tail

def states (g : Code E) := search g 10000 [] [(0, [])]

def closed (g : Code E) : Bool :=
  let xs := states g
  decide ((0, []) ∈ xs) && xs.all fun s => (next g s).all fun t => decide (t ∈ xs)

theorem reach_iff {g : Code E} (h : closed g = true) (s : State E) :
    Reach g s ↔ s ∈ states g := by
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  constructor
  · intro r
    induction r with
    | start => exact h.1
    | step _ edge ih => exact h.2 _ ih _ edge
  · exact sound g _ [] [(0, [])] (by simp) (by simp [Reach.start]) s

omit [DecidableEq E] in
def Returns (gs : List (Code E)) (w : List E) : Prop :=
  ∃ g ∈ gs, ∃ s, Reach g s ∧ w ∈ finish g s

def words (gs : List (Code E)) := gs.flatMap fun g => (states g).flatMap (finish g)

def check (gs : List (Code E)) (table : List (List E)) : Bool :=
  let ws := words gs
  gs.all closed && ws.all (fun w => decide (w ∈ table)) && table.all (fun w => decide (w ∈ ws))

/-- For any finite number of transitions, including paths revisiting a block. -/
theorem exact_table {gs : List (Code E)} {table : List (List E)} (h : check gs table = true) (w : List E) :
    Returns gs w ↔ w ∈ table := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have eq : w ∈ words gs ↔ w ∈ table := ⟨h.1.2 w, h.2 w⟩
  rw [← eq]
  simp only [Returns, words, List.mem_flatMap]
  exact exists_congr fun g => and_congr_right fun hg =>
    exists_congr fun s => and_congr_left fun _ => reach_iff (h.1.1 g hg) s

end LinkDispatch.Graph
