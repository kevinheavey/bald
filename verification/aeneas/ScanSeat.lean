import ScanReplay
import ScanStarts

/-! The scan order that `ScanOrder::new` builds has the places of the command: its ranks come from `complete_ranks` and its starts from
`archive_starts`. That `new` calls the two like this is compared by reading. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Shelf Place Lazy)
namespace ScanSeat
open DrainRun ScanStarts
open ScanVisits (ScanOrder Placed)

/-- What `new` puts into the order. `rank` and `arch` describe the inputs. -/
structure Built (o : ScanOrder) (rank : Nat → Nat) (arch : Nat → Option Str) : Prop where
  same : o.start.val.length = o.rank.val.length
  ranks : ∀ i, i < o.rank.val.length → ScanVisits.rankOf o i = rank i
  starts : ∀ i, i < o.rank.val.length → ScanVisits.startOf o i = startsOf rank arch i

variable {o : ScanOrder} {rank : Nat → Nat} {arch : Nat → Option Str} {pl : Nat → Place} {size : Nat → Nat}

/-- The order gives the places. -/
theorem placed_exact (b : Built o rank arch) (laid : Laid o.rank.val.length rank arch pl) (small : ∀ i, i < o.rank.val.length → (pl i).shelf < size (pl i).unit) :
    Placed o size pl where
  same := b.same
  small := small
  unit := fun i j hi hj => by rw [b.ranks i hi,b.ranks j hj]; exact laid.unit i j hi hj
  shelf := fun i j hi hj same => by
    rw [b.ranks i hi,b.ranks j hj] at same
    rw [b.starts i hi,b.starts j hj]; exact (starts_shelves laid hi hj same).1
  row := fun i j hi hj same start => by
    rw [b.ranks i hi,b.ranks j hj] at same
    rw [b.starts i hi,b.starts j hj] at start
    exact (starts_shelves laid hi hj same).2.2 start

/-- The same for the files at these places. -/
theorem seated_exact {a : Archives} {us : List (List Shelf)} {place : Object → Place} (b : Built a.base.order rank arch) (laid : Laid a.base.order.rank.val.length rank arch pl)
    (members : ∀ o, Lazy us o ↔ ∃ i, a.member i = some o) (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length)
    (file : ∀ i o, a.file i = some o → pl i = place o) : Seated a us place where
  members := members
  unit := fun i j p q hp hq => by
    rw [← file i p hp,← file j q hq]
    have := laid.unit i j (within i p hp) (within j q hq)
    rw [← b.ranks i (within i p hp),← b.ranks j (within j q hq)] at this
    exact this
  shelf := fun i j p q hp hq same => by
    have hi := within i p hp
    have hj := within j q hq
    rw [← file i p hp,← file j q hq] at same ⊢
    have := (starts_shelves laid hi hj ((laid.units hi hj).mpr same)).2.1
    rw [← b.starts i hi,← b.starts j hj] at this
    exact this
  index := fun i j p q hp hq => by
    rw [← file i p hp,← file j q hq]
    exact laid.order i j (within i p hp) (within j q hq)
#print axioms placed_exact
#print axioms seated_exact
end ScanSeat
