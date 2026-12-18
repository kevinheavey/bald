import Std

-- Sorted index contract checked against production by aeneas/LinkClosureRefines.
namespace LinkClosure.Mir

abbrev Row := Nat × Nat × Nat

/-- On the sorted index the partition point is the length of the initial
run satisfying the first predicate. The suffix starts at that position. -/
def matching (rows : List Row) (hash : Nat) : List (Nat × Nat) :=
  let rest := rows.dropWhile (fun r => decide (r.1 < hash))
  (rest.takeWhile (fun r => decide (r.1 = hash))).map fun r =>
    (r.2.1, r.2.2)

end LinkClosure.Mir
