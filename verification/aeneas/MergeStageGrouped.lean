import ShardRegions
import MergeStage
import MergeAll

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

/-- Both routes with groups end like this (`dedup_in_batches_sound`, `dedup_sound`). -/
theorem shelves_of_routed {inputs : Inputs} {scans : Nat → List FragStage} {n top names : Nat} {tables : List (Slice Row)} {outs : List bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.ShardOut}
    (r : bald_layout_bin_merge_dedup.Routed inputs scans n top names tables outs) (fits : ∀ out ∈ outs, ∀ sz ∈ out.sizes.val, sz.val ≤ 2^32) :
    ∃ (batches : List Batch) (shelves : Shelves batches), (∀ (sh : Nat) out, outs[sh]? = some out → shelves.sizes sh = out.sizes.val ∧ shelves.aligns sh = out.aligns.val) ∧
      ∀ i, i < n → bald_layout_bin_merge_dedup.HasRows inputs scans batches tables i := by
  obtain ⟨batches,each,rows⟩ := r.batches
  have have_ (sh : Nat) (lt : sh < 32) : ∃ out, outs[sh]? = some out := ⟨_,List.getElem?_eq_getElem (by rw [r.count]; exact lt)⟩
  have : ∀ sh, ∃ (kept : Nat → List (bald_layout_bin_merge_dedup.Owned Hashes)) (tabs : List Table) (sizes aligns : List Std.U64),
      (sh < 32 → Stocked batches sh kept tabs sizes aligns ∧ ∀ sz ∈ sizes, sz.val ≤ 2^32) ∧ ∀ out, outs[sh]? = some out → sizes = out.sizes.val ∧ aligns = out.aligns.val := by
    intro sh
    by_cases lt : sh < 32
    · obtain ⟨out,at_⟩ := have_ sh lt
      obtain ⟨kept,tabs,stocked⟩ := each sh out at_
      exact ⟨kept,tabs,_,_,fun _ => ⟨stocked,fits out (List.mem_of_getElem? at_)⟩,fun out' at' => by rw [at_] at at'; cases at'; exact ⟨rfl,rfl⟩⟩
    · exact ⟨fun _ => [],[],[],[],fun no => absurd no lt,fun out at_ => by
        have := (List.getElem?_eq_some_iff.mp at_).1
        rw [r.count] at this
        exact absurd this lt⟩
  choose kept tabs sizes aligns h same using this
  exact ⟨batches,⟨kept,tabs,sizes,aligns,fun sh lt => (h sh lt).1,fun sh lt => (h sh lt).2⟩,same,rows⟩

theorem power_divides {a b : Nat} (x : ∃ k, a = 2^k) (y : ∃ k, b = 2^k) (le : a ≤ b) : a ∣ b := by
  obtain ⟨j,rfl⟩ := x
  obtain ⟨k,rfl⟩ := y
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)

/-- The table of section `i` in the finished layout, after `rebase_ends`. -/
def MovedRows (starts : List Std.Usize) (final : List Row) (bases : List Std.U64) (i : Nat) (fr : BaldStage.Fragments) : Prop :=
  ∀ (k : Nat) (e : BaldStage.Row), fr.entries[k]? = some e → ∃ (s : Std.Usize) (row : Row) (base : Std.U64), starts[i]? = some s ∧ final[s.val + k]? = some row ∧
    bases[row.shard.val]? = some base ∧ e.in_off.val = row.in_off.val ∧ e.len.val = row.len.val ∧ e.out_off.val = row.out_off.val + base.val

#print axioms shelves_of_routed
#print axioms power_divides
end bald_layout_bin_merge_finish
