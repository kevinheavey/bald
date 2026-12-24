import ShardRegions
import MergeStage
import MergeRecorded

/-! What the grouped route leaves for `Computed`: what its shards keep, and the rows
of its tables, moved by the bases of their shards. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (Bytes startOf fragment Rests Distinct Hashes PairOf Batch Stocked shardOfRec shardOf Book Cut grouped_rests)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core.long_table (Table)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped (Rec Inputs Current)

/-- The crates are translated one by one, so each entry of the catalog has a type of its own for a row. -/
abbrev Row := bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag

variable {σ : Type} [bald_layout_bin_merge_dedup.Foreign σ]

/-- What the 32 shards of the grouped route leave after these batches. -/
structure Shelves (batches : List Batch) where
  kept : Nat → Nat → List (bald_layout_bin_merge_dedup.Owned Hashes)
  tables : Nat → List Table
  sizes : Nat → List Std.U64
  aligns : Nat → List Std.U64
  /-- `stocked_new`, then `Stocked.next` with `place_groups_sound` for each batch -/
  each : ∀ sh < 32, Stocked batches sh (kept sh) (tables sh) (sizes sh) (aligns sh)
  /-- Bald refuses larger sections. -/
  fits : ∀ sh < 32, ∀ sz ∈ sizes sh, sz.val ≤ 2^32

theorem power_divides {a b : Nat} (x : ∃ k, a = 2^k) (y : ∃ k, b = 2^k) (le : a ≤ b) : a ∣ b := by
  obtain ⟨j,rfl⟩ := x
  obtain ⟨k,rfl⟩ := y
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)

/-- The table of section `i` in the finished layout, after `rebase_ends`. -/
def MovedRows (starts : List Std.Usize) (final : List Row) (bases : List Std.U64) (i : Nat) (fr : BaldStage.Fragments) : Prop :=
  ∀ (k : Nat) (e : BaldStage.Row), fr.entries[k]? = some e → ∃ (s : Std.Usize) (row : Row) (base : Std.U64), starts[i]? = some s ∧ final[s.val + k]? = some row ∧
    bases[row.shard.val]? = some base ∧ e.in_off.val = row.in_off.val ∧ e.len.val = row.len.val ∧ e.out_off.val = row.out_off.val + base.val

#print axioms power_divides
end bald_layout_bin_merge_finish
