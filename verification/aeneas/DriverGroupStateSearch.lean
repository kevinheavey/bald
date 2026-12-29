import DriverGroupStateWalk

/-! Specification for a range of positional Files with no mode events
or script memory. Successful results (including retries) represent One.
The inherited target therefore stays fixed. As in open_groups, only the
first retry overrides binary and only the second extends the search.
The callbacks supply resolution at the indexed input and rank, expansion
and the directory snapshot after forgetting and re-expanding this input.
Snapshots are in position order, as returned by script_search_dirs. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable

abbrev Dirs (D : Type) := List (Nat × D)

structure Calls (D E I A : Type) where
  target : Option Bool
  binary : Nat → Bool
  resolve : Nat → List D → Except E I
  expand : Nat → List D → Option Bool → I → Except E A
  refresh : Nat → Dirs D → Except E A → Dirs D

variable {D E I A : Type} (c : Calls D E I A)

def changed (i : Nat) := c.target.filter (· != c.binary i)

def earlier (i : Nat) (dirs : Dirs D) : List D :=
  (dirs.takeWhile fun p => p.1 < i).map Prod.snd

abbrev Change (D E A : Type) := Effect (Except E A) (Dirs D)

def retry (i : Nat) (dirs : Dirs D) (extra : List D) (mode : Option Bool) :
    Change D E A :=
  let result := (c.resolve i extra).bind (c.expand i extra mode)
  (some result, c.refresh i dirs result)

def first (i : Nat) (dirs : Dirs D) : Change D E A :=
  match changed c i with
  | none => (none,dirs)
  | some b => retry c i dirs [] (some b)

/-- The decision to search again uses both outputs of the first retry.
In particular an Err from a target retry can be overwritten again. -/
def visit (i : Nat) (dirs : Dirs D) (g : Except E A) : Change D E A :=
  let f := first c i dirs
  match f.1.getD g with
  | .ok _ => f
  | .error _ =>
    let extra := earlier i f.2
    if extra.isEmpty then f else retry c i f.2 extra none

theorem direct (i : Nat) (dirs : Dirs D) (g : Except E A)
    (same : changed c i = none) (empty : earlier i dirs = []) :
    visit c i dirs g = (none,dirs) := by
  cases g <;> simp [visit, first, same, empty]

theorem twice (i : Nat) (dirs : Dirs D) (g : Except E A) (b : Bool) (err : E)
    (different : changed c i = some b) (failed : c.resolve i [] = .error err)
    (nonempty : earlier i (c.refresh i dirs (.error err)) ≠ []) :
    let ds := c.refresh i dirs (.error err)
    visit c i dirs g = retry c i ds (earlier i ds) none := by
  simp [visit, first, different, retry, failed, Except.bind, nonempty]

#print axioms direct
#print axioms twice
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
