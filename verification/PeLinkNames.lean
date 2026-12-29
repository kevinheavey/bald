import PeLinkFields

/-! How Bald finds the address of a name, and what its tables have to hold for that. See clanker-docs/pe-link-claim.md.

The layout leaves a table for each kind of thing that a name can be. `Tables.Finds` is the search through them, which the Rust's
`resolve_name` does, and `Tables.Fits` says what the rows mean, each only if the search gets there. Selection, layout and imports owe that. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-- What the search returns. -/
inductive Found where
  /-- An address, and the output section if a section of an input or of the linker defines the name. -/
  | address (a : Nat) (out : Option Nat)
  | number (n : Nat)
  /-- Stands in for a name that `/force` leaves undefined. -/
  | missing (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The tables that the search reads. -/
structure Tables where
  definition : String → Option (Nat × Nat)
  absolute : String → Option Nat
  missing : String → Bool
  slot : String → Option Nat
  thunk : String → Option Nat
  weak : String → Option String
  alternate : String → Option String

namespace Tables
variable (T : Tables)

/-- Nothing defines the name itself: neither a section, a number, the image base nor an import slot. -/
structure Open (n : String) : Prop where
  definition : T.definition n = none
  absolute : T.absolute n = none
  base : n ≠ "__ImageBase"
  slot : ∀ x, n = "__imp_" ++ x → T.slot x = none

/-- A weak name is the number `v` instead of what it falls back to. Only the name that the relocation has can be, and not if its data is in a DLL. -/
def Null (own : Option Nat) (first n w : String) (v : Nat) : Prop := n = first ∧ w ≠ "__imp_" ++ n ∧ own = some v

/-- **The search** for the name `first`, which has come to a name. `own` is the number that a weak symbol has in the object itself. -/
inductive Finds (own : Option Nat) (first : String) : String → Found → Prop
  | definition {n a k} (is : T.definition n = some (a,k)) : Finds own first n (.address a (some k))
  | absolute {n v} (no : T.definition n = none) (is : T.absolute n = some v) :
    Finds own first n (if (v = 0 ∨ v = 2^64-1) ∧ T.missing n = true then .missing v else .number v)
  | base (no : T.definition "__ImageBase" = none) (no' : T.absolute "__ImageBase" = none) : Finds own first "__ImageBase" (.address 0 none)
  | slot {x a} (no : T.definition ("__imp_" ++ x) = none) (no' : T.absolute ("__imp_" ++ x) = none) (is : T.slot x = some a) :
    Finds own first ("__imp_" ++ x) (.address a none)
  | null {n w v} (open_ : T.Open n) (is : T.weak n = some w) (null : Null own first n w v) : Finds own first n (.number v)
  | weak {n w r} (open_ : T.Open n) (is : T.weak n = some w) (no : ∀ v, ¬Null own first n w v) (rest : Finds own first w r) : Finds own first n r
  | thunk {n a} (open_ : T.Open n) (no : T.weak n = none) (is : T.thunk n = some a) : Finds own first n (.address a none)
  | alternate {n w r} (open_ : T.Open n) (no : T.weak n = none) (no' : T.thunk n = none) (is : T.alternate n = some w)
    (rest : Finds own first w r) : Finds own first n r

/-- The same for data of a DLL that has to be corrected at startup: the field is computed for the slot. -/
def value : Meant → Nat ⊕ Nat
  | .address a | .corrected a => .inl a
  | .number n => .inr n

/-- What a name has to be computed as, if it has a meaning. -/
def means (a : Assigned) (x : Selected) (n : String) : Option (Nat ⊕ Nat) := ((x.names n).bind (a.meant x)).map value

/-- **What the rows mean.** Only names with a meaning count, and only what the search reads. -/
structure Fits (a : Assigned) (x : Selected) : Prop where
  definition : ∀ n v k p, T.definition n = some (v,k) → means a x n = some p → p = .inl v
  absolute : ∀ n v p, T.definition n = none → T.absolute n = some v → means a x n = some p → p = .inr v
  /-- Without `/force` nothing stays undefined. -/
  missing : ∀ n, T.missing n = false
  base : ∀ p, T.definition "__ImageBase" = none → T.absolute "__ImageBase" = none → means a x "__ImageBase" = some p → p = .inl 0
  slot : ∀ n v p, T.definition ("__imp_" ++ n) = none → T.absolute ("__imp_" ++ n) = none → T.slot n = some v → means a x ("__imp_" ++ n) = some p → p = .inl v
  thunk : ∀ n v p, T.Open n → T.weak n = none → T.thunk n = some v → means a x n = some p → p = .inl v
  /-- A name that gives way to another means the same. -/
  weak : ∀ n w p, T.Open n → T.weak n = some w → means a x n = some p → means a x w = some p
  alternate : ∀ n w p, T.Open n → T.weak n = none → T.thunk n = none → T.alternate n = some w → means a x n = some p → means a x w = some p

end Tables

/-- The number that a weak symbol has in the object itself is what its name means, where the search takes it. -/
def Tables.Own (T : Tables) (a : Assigned) (x : Selected) (own : Option Nat) (first : String) : Prop :=
  ∀ w v p, T.Open first → T.weak first = some w → Null own first first w v → means a x first = some p → p = .inr v

/-- **The search finds what the name means.** -/
theorem Tables.Fits.finds {T : Tables} {a : Assigned} {x : Selected} (h : T.Fits a x) {own : Option Nat} {first : String} (number : T.Own a x own first)
    {n : String} {r : Found} (found : T.Finds own first n r) : ∀ {p}, means a x n = some p →
      match (motive := Found → Prop) r with
      | .address v _ => p = .inl v
      | .number v => p = .inr v
      | .missing _ => False := by
  induction found with
  | definition is => exact h.definition _ _ _ _ is
  | absolute no is => intro p; simpa [h.missing] using h.absolute _ _ _ no is
  | base no no' => exact h.base _ no no'
  | slot no no' is => exact h.slot _ _ _ no no' is
  | @null n w v open_ is null =>
    obtain ⟨rfl,_⟩ := id null
    exact number _ _ _ open_ is null
  | weak open_ is _ _ ih => exact fun m => ih (h.weak _ _ _ open_ is m)
  | thunk open_ no is => exact h.thunk _ _ _ open_ no is
  | alternate open_ no no' is _ ih => exact fun m => ih (h.alternate _ _ _ open_ no no' is m)

end PeLink.Meaning
