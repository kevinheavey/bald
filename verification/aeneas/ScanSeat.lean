import ScanReplay
import ScanStarts
import ScanGrouped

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

private theorem starts_up {α : Type} (rank : Nat → Nat) (arch : Nat → Option α) (i : Nat) : ∀ k, startsOf rank arch i ≤ startsOf rank arch (i + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    have := starts_up rank arch i k
    have := starts_le rank arch (i + k)
    rw [← Nat.add_assoc,startsOf]
    split <;> omega

private theorem starts_own {α : Type} (rank : Nat → Nat) (arch : Nat → Option α) : ∀ i, startsOf rank arch (startsOf rank arch i) = startsOf rank arch i
  | 0 => rfl
  | i + 1 => by
    by_cases h : Joined rank arch i
    · rw [show startsOf rank arch (i + 1) = startsOf rank arch i by rw [startsOf,ite_eq_left h]]
      exact starts_own rank arch i
    · have e : startsOf rank arch (i + 1) = i + 1 := by rw [startsOf,ite_eq_right h]
      rw [e,e]

/-- From its start to each member, an archive has every input. -/
theorem starts_rows {α : Type} (rank : Nat → Nat) (arch : Nat → Option α) {i n : Nat} (h1 : startsOf rank arch i ≤ n) (h2 : n ≤ i) :
    startsOf rank arch n = startsOf rank arch i := by
  have up1 := starts_up rank arch (startsOf rank arch i) (n - startsOf rank arch i)
  have up2 := starts_up rank arch n (i - n)
  rw [starts_own,show startsOf rank arch i + (n - startsOf rank arch i) = n by omega] at up1
  rw [show n + (i - n) = i by omega] at up2
  omega

/-- The members of an archive have numbers in a row. -/
theorem archive_rows (b : Built o rank arch) {i n j : Nat} (h1 : i ≤ n) (h2 : n ≤ j) (hj : j < o.rank.val.length) (same : ScanVisits.startOf o i = ScanVisits.startOf o j) :
    ScanVisits.startOf o n = ScanVisits.startOf o i := by
  rw [b.starts i (by omega),b.starts j hj] at same
  rw [b.starts i (by omega),b.starts n (by omega)]
  have up1 := starts_up rank arch i (n - i)
  have up2 := starts_up rank arch n (j - n)
  rw [show i + (n - i) = n by omega] at up1
  rw [show n + (j - n) = j by omega] at up2
  omega

/-- What `grouped` needs of the order. -/
theorem order_rows (b : Built o rank arch) (laid : Laid o.rank.val.length rank arch pl) : ScanGrouped.Rows (ProviderPick.scan o) where
  size := ⟨b.same⟩
  up i j le hj := by
    have ei := b.ranks i (Nat.lt_of_le_of_lt le hj)
    have ej := b.ranks j hj
    change ScanVisits.rankOf o i ≤ ScanVisits.rankOf o j
    rw [ei,ej]
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have hi : i < o.rank.val.length := Nat.lt_trans lt hj
      have := (laid.order i j hi hj).mp lt
      have := laid.unit j i hj hi
      unfold Place.Lt at *
      omega
    · exact Nat.le_refl _
  first i hi := by
    change ScanVisits.startOf o i ≤ i
    rw [b.starts i hi]; exact starts_le rank arch i
  whole i k hi low high := by
    have hk : k < o.rank.val.length := Nat.lt_of_le_of_lt high hi
    change ScanVisits.startOf o i ≤ k at low
    change ScanVisits.startOf o k = ScanVisits.startOf o i
    rw [b.starts i hi] at low ⊢
    rw [b.starts k hk]; exact starts_rows rank arch low high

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
  within := fun i j p q hp hq same => by
    rw [← file i p hp,← file j q hq]
    have same : ScanVisits.startOf a.base.order i = ScanVisits.startOf a.base.order j := same
    rw [b.starts i (within i p hp),b.starts j (within j q hq)] at same
    rw [← (laid.start i (within i p hp)).1,← (laid.start j (within j q hq)).1,same]
#print axioms placed_exact
#print axioms archive_rows
#print axioms order_rows
#print axioms seated_exact
end ScanSeat
