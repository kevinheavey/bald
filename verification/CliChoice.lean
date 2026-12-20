import CliDriver

/-! A selector is interpreted in the grammar active at its own head.
When a change of grammar would make the selector an operand, ignore it.
This specification uses the complete set of destination boundaries,
without maintaining any search cursors. -/
namespace CliChoice
open CliDriver CliGroups

structure Offer (α : Type) where
  pe : Bool
  name : Option α
  deriving Repr, DecidableEq

/-- A missing operand is an offer to restore the fallback with no name.
An ordinary group has no offer at all. A visible separator skips to EOF. -/
structure Plan (α : Type) where
  limit : Nat
  read : Grammar → Nat → Nat × Option (Offer α)
  progress : ∀ g i, i < limit → i < (read g i).1 ∧ (read g i).1 ≤ limit
  positions : Grammar → List Nat

variable {α : Type}

def accept (p : Plan α) (o : Origin) (pe : Bool) (i : Nat) (a : Offer α) : Bool :=
  a.pe == pe || decide (i ∈ p.positions (grammar o a.pe false))

/-- Collect eligible offers in command-line order. The history includes
later offers even when the ELF driver only needs its first one. -/
def history (p : Plan α) (o : Origin) (pe : Bool) (i : Nat) : List (Offer α) :=
  if _h : i < p.limit then
    let step := p.read (grammar o pe false) i
    match step.2.filter (accept p o pe i) with
    | none => history p o pe step.1
    | some a => a :: history p o a.pe step.1
  else []
termination_by p.limit - i
decreasing_by
  all_goals
    have := p.progress (grammar o pe false) i _h
    omega

def result (o : Origin) (prev : Option α) (xs : List (Offer α)) : Option α :=
  let winner := if o = .elf then xs.head? else xs.getLast?
  match winner with
  | none => prev
  | some a => a.name

theorem cons (o : Origin) (prev : Option α) (a : Offer α) (xs : List (Offer α)) :
    result o prev (a :: xs) = if o = .elf then a.name else result o a.name xs := by
  cases o <;> cases xs <;> rfl

/-- An option owned by the proposed grammar cannot change its own role. -/
theorem veto (p : Plan α) (o : Origin) (pe : Bool) (i : Nat) (a : Offer α) (j : Nat)
    (inside : i < p.limit) (read : p.read (grammar o pe false) i = (j, some a))
    (change : a.pe ≠ pe) (hidden : i ∉ p.positions (grammar o a.pe false)) :
    history p o pe i = history p o pe j := by
  rw [history, dite_eq_left inside]
  simp [Option.filter, read, accept, change, hidden]

theorem keep (p : Plan α) (o : Origin) (pe : Bool) (i : Nat) (a : Offer α) (j : Nat)
    (inside : i < p.limit) (read : p.read (grammar o pe false) i = (j, some a))
    (visible : a.pe = pe ∨ i ∈ p.positions (grammar o a.pe false)) :
    history p o pe i = a :: history p o a.pe j := by
  rw [history, dite_eq_left inside]
  have accepted : accept p o pe i a := by simpa [accept] using visible
  simp [Option.filter, read, accepted]


/-- Inspect just one group in the current grammar, on the original
command line. Every step either consumes a head or finishes at EOF. -/
def readGroup (words : List String) (width : Grammar → Arity)
    (decode : Grammar → Group → Option (Offer α)) (g : Grammar) (i : Nat) :=
  match words.drop i with
  | [] | "--" :: _ => (words.length, none)
  | x :: xs =>
    let n := width g x xs.head?
    (min words.length (i + 1 + n), decode g ⟨x, xs.take n⟩)

def ofArgs (words : List String) (width : Grammar → Arity)
    (decode : Grammar → Group → Option (Offer α)) : Plan α where
  limit := words.length
  read := readGroup words width decode
  progress := by
    intro g i inside
    unfold readGroup
    split <;> simp <;> omega
  positions g := cuts 0 (split (width g) words).options

theorem stop (words : List String) (width : Grammar → Arity)
    (decode : Grammar → Group → Option (Offer α)) (o : Origin) (pe : Bool)
    (i : Nat) (xs : List String) (last : words.drop i = "--" :: xs) :
    history (ofArgs words width decode) o pe i = [] := by
  have inside : i < words.length := by
    have := congrArg List.length last
    simp at this; omega
  have read : (ofArgs words width decode).read (grammar o pe false) i = (words.length, none) := by
    simp [ofArgs, readGroup, last]
  change i < (ofArgs words width decode).limit at inside
  rw [history, dite_eq_left inside]
  simp only [read, Option.filter]
  rw [history, dite_eq_right (by simp [ofArgs])]

end CliChoice
