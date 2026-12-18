-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
namespace Relr.RustSettle.Mir

inductive Pass (α : Type) where
  | retry
  | ready (current : Option α)
  deriving DecidableEq, Repr

def bytes (w : Nat) :=
  w

def view (xs : List Nat) :=
  xs

def words (xs : List Nat) :=
  xs

def count (xs : List Nat) :=
  xs.length

def settleBy {α : Type} (hint : Nat) (table : Option (Nat × α)) (w : Nat)
    (other : Bool) (len : α → Nat) : Nat × Pass α :=
  match table with
  | some (available, data) =>
    if ((((len data) * (bytes w)) % 2^64) > available) then
      ((max available (((len data) * (bytes w)) % 2^64)), .retry)
    else
      if other then
        ((max available (((len data) * (bytes w)) % 2^64)), (.ready (some data)))
      else
        ((max available (((len data) * (bytes w)) % 2^64)), .retry)
  | none =>
    if other then
      (hint, (.ready none))
    else
      (hint, .retry)

def settle (hint : Nat) (table : Option (Nat × List Nat)) (w : Nat)
    (other : Bool) : Nat × Pass (List Nat) :=
  settleBy hint table w other count

end Relr.RustSettle.Mir
