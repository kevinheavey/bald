import IndexedList
import RelrDualScatter
import RelrSparsePlan

-- Standalone contract for the history proofs. See scripts/check-relr-aeneas.sh.
-- The cut is after the dynamic lookup, span and count conversion.
namespace Relr.Sparse.Mir
open Store Dual.Compact

def admitted (tagged area : Nat × Nat) (count splitAt : Nat) : Bool :=
  tagged == area && !(decide (splitAt > count)) && !(decide (count - splitAt > 2^12))

variable {α : Type}

def fill (gone : α → Bool) (old coming : List α) :
    Option (Nat × List (Nat × α)) := do
  let splitAt := old.length
  let hs := (List.range' 0 splitAt).filter fun i => old[i]?.elim true gone
  let n := splitAt - hs.length + coming.length
  let filled := min hs.length coming.length
  let put := hs.zip coming
  let extra := (coming.drop filled).indexedFrom splitAt
  let last := (List.range' n (splitAt-n)).reverse.filter fun i => !decide (i ∈ hs)
  let remaining := (hs.drop filled).filter fun i => decide (i < n)
  let rest ← donate (fun i => old[i]?) remaining last
  return (n, put ++ extra ++ rest)

structure Staged where
  writes : List Write
  used : Option (Nat × Nat)
  deriving DecidableEq

/-- with_used runs after staging all writes, including the suffix.
It can return none while the caller still owns a nonempty queue. -/
def stage (gone relative : α → Bool) (wire : α → List Nat)
    (offset capacity : Nat) (old other new : List α) : Option Staged := do
  let coming := new.filter relative
  let others := new.filter fun r => !relative r
  let (n, puts) ← fill gone old coming
  let tail := other.filter (fun r => !gone r) ++ others
  let bytes := (n + tail.length) * 24
  let prefixWrites := puts.map fun p => Write.mk (offset + p.1 * 24) (wire p.2)
  let writes := prefixWrites ++ putAll [⟨offset + n * 24, tail.flatMap wire⟩]
  return ⟨writes, if bytes ≤ capacity then some (bytes, n) else none⟩

end Relr.Sparse.Mir
