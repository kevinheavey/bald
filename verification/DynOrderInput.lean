import DynWire

namespace Relr.Dynamic.Order
open Wire

inductive Lane where
  | relative | symbolic | tp | irelative
  deriving DecidableEq, Repr

abbrev Runs := List (List (Lane × Record))

def inLane (k : Lane) (files : Runs) : List Record :=
  files.flatMap fun f => (f.filter (fun row => row.1 == k)).map Prod.snd

theorem file_order (k : Lane) (files : Runs) :
    inLane k files = (files.flatten.filter (fun row => row.1 == k)).map Prod.snd := by
  induction files with
  | nil => rfl
  | cons f fs ih => simp [inLane] at ih ⊢; exact ih

end Relr.Dynamic.Order
