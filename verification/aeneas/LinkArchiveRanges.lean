import LinkArchiveKey
import LinkKeyHome
import LinkKeyMapped

/-! The partitioned builder reserves whole words for routed
definitions, counting duplicates. Only the first occurrence of a
stamp in each shard consumes an ordinal. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Archive
set_option maxHeartbeats 3200000

structure Route where
  hash : Std.U64
  stamp : Keys.Stamp

structure Catalog where
  routes : List Route
  multi : Nat → Keys.Stamp → Bool
  dup : Nat → Keys.Stamp → Bool

namespace Catalog

def records (t : Catalog) (i : Nat) :=
  (t.routes.filter fun row => Keys.shardIndex row.hash == i).map Route.stamp

def names (t : Catalog) (i : Nat) := Keys.Extra.names (t.records i)

def width (t : Catalog) (i : Nat) := Keys.hostIndex (((t.records i).length+63)/64)

def widths (t : Catalog) : Keys.Widths := (List.range 16).map t.width

def capacity (t : Catalog) := Keys.extent t.widths * 64

def limit (t : Catalog) := Keys.hostIndex t.capacity

def start (t : Catalog) (i : Nat) := Keys.boundary t.widths i * 64

def position (t : Catalog) (i : Nat) (s : Keys.Stamp) := t.start i + (t.names i).idxOf s

structure Fits (t : Catalog) : Prop where
  counts : ∀ i, i < 16 → (t.records i).length ≤ Std.Usize.max
  packed : t.capacity * 4 ≤ Std.Usize.max
  tag : t.capacity < 2^31

variable {t : Catalog} {i j : Nat} {s q : Keys.Stamp}

theorem width_at (t : Catalog) (lt : i < 16) : t.widths[i]? = some (t.width i) := by
  simp [widths,lt]

theorem Fits.words (fit : t.Fits) (lt : i < 16) :
    (t.width i).val = ((t.records i).length+63)/64 := by
  apply Keys.host_index
  have := fit.counts i lt
  omega

theorem Fits.limit (fit : t.Fits) : t.limit.val = t.capacity := by
  apply Keys.host_index
  have := fit.packed
  omega

private theorem grows (ss xs : List Keys.Stamp) :
    (Keys.Extra.order ss xs).length ≤ ss.length + xs.length := by
  induction xs generalizing ss with
  | nil => simp [Keys.Extra.order]
  | cons x xs ih =>
    change (Keys.Extra.order (Keys.Extra.appendNew ss x) xs).length ≤ _
    apply (ih _).trans
    unfold Keys.Extra.appendNew
    split <;> simp
    omega

theorem occupied (t : Catalog) (i : Nat) : (t.names i).length ≤ (t.records i).length := by
  simpa [names,Keys.Extra.names] using grows [] (t.records i)

theorem Fits.step (fit : t.Fits) (lt : i < 16) :
    t.start (i+1) = t.start i + (t.width i).val*64 ∧
    t.start i + (t.names i).length ≤ t.start (i+1) ∧ t.start (i+1) ≤ t.capacity := by
  have hit := width_at t lt
  have enough := occupied t i
  have total := Keys.within_table hit
  have words := fit.words lt
  unfold start capacity
  rw [Keys.boundary_step hit]
  omega

theorem Fits.inside (fit : t.Fits) (lt : i < 16) (mem : s ∈ t.names i) :
    t.start i < t.position i s + 1 ∧ t.position i s + 1 ≤ t.start (i+1) ∧
      t.position i s + 1 ≤ t.capacity := by
  obtain ⟨_,enough,extent⟩ := fit.step lt
  have index := List.idxOf_lt_length_of_mem mem
  unfold position
  omega

theorem Fits.separate (fit : t.Fits) (li : i < 16) (lj : j < 16)
    (a : s ∈ t.names i) (b : q ∈ t.names j) (same : t.position i s = t.position j q) :
    i = j ∧ s = q := by
  obtain ⟨lo,hi,_⟩ := fit.inside li a
  obtain ⟨lo',hi',_⟩ := fit.inside lj b
  have mono : ∀ u v, u ≤ v → t.start u ≤ t.start v := fun _ _ le =>
    Nat.mul_le_mul_right _ (Keys.boundary_le _ le)
  have eq : i = j := by
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · have := mono (i+1) j lt
      omega
    · exact eq
    · have := mono (j+1) i gt
      omega
  subst j
  exact ⟨rfl,Keys.Extra.idx_unique a b (Nat.add_left_cancel same)⟩

theorem appears : s ∈ t.names i ↔
    ∃ row ∈ t.routes, Keys.shardIndex row.hash = i ∧ row.stamp = s := by
  simp [names,Keys.Extra.names,Keys.Extra.member,records,and_assoc]

end Catalog
end LinkReference.Archive
