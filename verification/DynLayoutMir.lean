-- How Bald numbers versions. The theorems about the Rust are in aeneas/ListedNeeds.lean and aeneas/OwnVersions.lean.
import Std

namespace Relr.Dynamic.Layout.Mir

def first (definitions : Nat) := 2 + definitions
def node (ordinal : Nat) := 2 + ordinal * 1
def fits (n : Nat) := decide (n ≤ 32768)
def weakImport (lld strongRef : Bool) := if lld then !strongRef else false

/-- Return the assigned index, flags and next free index. -/
def intern (next : Nat) (old : Option (Nat × Nat)) (weak : Bool) : Nat × Nat × Nat :=
  match old with
  | some (i,flags) => (i, if weak then flags else 0, next)
  | none => (next, if weak then 2 else 0, next + 1)

def explicitIndex (empty defaultAlias : Bool) (lookup script : Option Nat) : Nat :=
  let chosen := if empty then
      (if !defaultAlias then some (1 ||| 32768) else none)
    else lookup.map (fun i => if defaultAlias then i else i ||| 32768)
  (chosen.orElse fun _ => script).getD 1

end Relr.Dynamic.Layout.Mir
