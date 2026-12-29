import Std

/-! A model of enumerate(iter_mut(groups)). Each step reads the current
vector, then either leaves the borrow untouched or stores through it.
The iterator and exclusive-borrow laws are modeled here, not extracted.
The step relation will be instantiated with normal ULLBC runs. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable

variable {G S : Type}

/-- The outer option records whether a store took place. In particular
a store of a fresh error is distinct from retaining the old error. -/
abbrev Effect (G S : Type) := Option G × S

def commit (gs : List G) (i : Nat) : Option G → List G
  | none => gs
  | some g => gs.set i g

def Walk (step : Nat → S → G → Effect G S → Prop) :
    Nat → Nat → List G → S → List G × S → Prop
  | 0, _, gs, s, out => out = (gs,s)
  | n+1, i, gs, s, out => ∃ g e, gs[i]? = some g ∧ step i s g e ∧
      Walk step n (i+1) (commit gs i e.1) e.2 out

/-- Functional specification on the original rows. The state of the
search is threaded in order, even when a replacement is another Err. -/
def collect (visit : Nat → S → G → Effect G S) : Nat → S → List G → List G × S
  | _, s, [] => ([],s)
  | i, s, g :: gs =>
    let e := visit i s g
    let rest := collect visit (i+1) e.2 gs
    (e.1.getD g :: rest.1, rest.2)

theorem frame (step : Nat → S → G → Effect G S → Prop)
    (visit : Nat → S → G → Effect G S)
    (row : ∀ i s g e, step i s g e ↔ e = visit i s g)
    (before rows after : List G) (s : S) (out : List G × S) :
    Walk step rows.length before.length (before ++ rows ++ after) s out ↔
      let r := collect visit before.length s rows
      out = (before ++ r.1 ++ after, r.2) := by
  induction rows generalizing before s with
  | nil => simp [Walk, collect]
  | cons g rows ih =>
    let e := visit before.length s g
    have read : (before ++ (g :: rows) ++ after)[before.length]? = some g := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have write : commit (before ++ (g :: rows) ++ after) before.length e.1 =
        (before ++ [e.1.getD g]) ++ rows ++ after := by
      cases h : e.1 <;> simp [commit, List.append_assoc, List.set_append_right]
    simp only [List.length_cons, Walk, read, Option.some.injEq, row, exists_and_left,
      exists_eq_left', exists_eq_left]
    rw [write]
    have more := ih (before ++ [e.1.getD g]) e.2
    simp only [List.length_append, List.length_singleton] at more
    rw [more]
    simp [collect, e, List.append_assoc]

#print axioms frame
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
