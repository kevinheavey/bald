import ShardRegions
import MergeStage
import MergeRecorded

/-! From the grouped route to `Computed`. Each output name gets a `Pool` with the
hashes that its shards keep, and each row of a table is the result of its
fragment, moved by the base of its shard. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_dedup (Bytes startOf fragment Rests Distinct Hashes PairOf Recorded Shelf shardOfRec shardOf Book Cut grouped_rests)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_core.long_table (Table)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped (Rec Inputs Current)

/-- The crates are translated one by one, so each entry of the catalog has a type of its own for a row. -/
abbrev Row := bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag

variable {σ : Type} [bald_layout_bin_merge_dedup.Foreign σ]

/-- What the 32 shards of the grouped route leave. -/
structure Shelves (inputs : Inputs) (starts : List Std.Usize) (final : List Row) (records : List (List Rec)) where
  tables : Nat → List Table
  sizes : Nat → List Std.U64
  aligns : Nat → List Std.U64
  current : Nat → Current
  budget : Nat → Nat
  /-- `place_groups_sound` -/
  each : ∀ sh < 32, Shelf inputs starts final sh (budget sh) (fun r => r ∈ records.flatten ∧ shardOfRec r = sh) 0 (tables sh) (sizes sh) (aligns sh) (current sh)
  /-- Bald refuses larger sections. -/
  fits : ∀ sh < 32, ∀ sz ∈ sizes sh, sz.val ≤ 2^32

theorem power_divides {a b : Nat} (x : ∃ k, a = 2^k) (y : ∃ k, b = 2^k) (le : a ≤ b) : a ∣ b := by
  obtain ⟨j,rfl⟩ := x
  obtain ⟨k,rfl⟩ := y
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)

/-- The pool of one name, and the rows of its sections before their base is added. -/
theorem grouped_pool {inputs : Inputs} {starts : List Std.Usize} {final : List Row} {records : List (List Rec)}
    {counts : List Std.U32} {scans : Nat → List FragStage} (recorded : Recorded records counts scans) (shelves : Shelves inputs starts final records)
    (n : Nat) {regions : Array Region 32#usize} (is : ∀ sh < 32, ∃ sz a, (shelves.sizes sh)[n]? = some sz ∧ (shelves.aligns sh)[n]? = some a ∧
      regions.val[sh]? = some (sz,a)) {first size : Nat} {bases : List Std.U64} (laid : Laid regions.val first bases 32 size) (distinct : Distinct (PairOf (σ := σ))) :
    ∃ q : BaldStage.Pool, q.Key = (Hashes × Nat) ∧ ∀ (i : Nat) (c : Std.U32) (data : Slice Std.U8) (strings : Bool) (u : Nat) (al : Std.U64) (nm : Std.U32), counts[i]? = some c →
      Cut (σ := σ) data.val strings u true (scans i) data.val.length → inputs.name.val[i]? = some nm → nm.val = n → inputs.align.val[i]? = some al → (∃ m, al.val = 2^m) →
      ∀ (k : Nat) (f : FragStage), (scans i)[k]? = some f → 0 < f.len.val → ∃ (sh : Nat) (s : Std.Usize) (row : Row) (base : Std.U64) (out : Nat),
        starts[i]? = some s ∧ final[s.val + k]? = some row ∧ row.in_off.val = startOf (scans i) k ∧ row.len = f.len ∧ row.shard.val = sh ∧
        bases[sh]? = some base ∧ q.bases sh = base.val ∧ row.out_off.val = out ∧ Rests q.stands (q.kept sh) al.val (fragment data (scans i) k f) out ∧
        base.val % al.val = 0 ∧ first ≤ base.val ∧ base.val + q.tops sh ≤ size := by
  have rests (sh : Nat) (lt : sh < 32) := grouped_rests recorded (shelves.each sh lt) (shelves.fits sh lt)
  choose kept_ rests using rests
  let kept (sh : Nat) : List (bald_layout_bin_merge_dedup.Owned (Hashes × Nat)) := if h : sh < 32 then kept_ sh h n else []
  have length : regions.val.length = 32 := regions.property
  refine ⟨⟨Hashes × Nat,PairOf (σ := σ),kept,_,_,distinct,fun sh => ?_,laid_apart (shards := 32#usize) length laid⟩,rfl,
    fun i c data strings u al nm hc cut hn vn ha pow k f at_ some_ => ?_⟩
  · dsimp only [kept]
    split
    · rename_i lt
      obtain ⟨sz,a,hs,_,hr⟩ := is sh lt
      have := (rests sh lt).1 n sz hs
      simpa [bald_layout_bin_merge_finish.at_,hr] using this
    · trivial
  · have lt : shardOf 32 f < 32 := bald_layout_bin_merge_dedup.shard_small 32 f (by decide)
    obtain ⟨sz,a,hs,hal,hr⟩ := is _ lt
    obtain ⟨⟨le,pow'⟩,s,row,out,h1,h2,h3,h4,h5,h6,h7⟩ := (rests _ lt).2 i c data strings u n sz a al nm hc cut hn vn ha hs hal k f at_ rfl
    obtain ⟨base,hb,_,far⟩ := laid.each _ _ lt hr
    have book := (rests _ lt).1 n sz hs
    have below := h7.below book
    have inside : (fragment data (scans i) k f).length = f.len.val := by
      have := (cut.pieces k f at_).1.inside
      simp [fragment]
      omega
    have filled : 0 < sz.val := by omega
    obtain ⟨from_,even,upto⟩ := far filled
    dsimp only at even upto
    refine ⟨_,s,row,base,out,h1,h2,h3,h4,h5,hb,by simp [bald_layout_bin_merge_finish.at_,hb],h6,?_,?_,from_,?_⟩
    · dsimp only [kept]
      rw [dite_eq_left lt]
      exact h7
    · have some' : 0 < a.val := by obtain ⟨m,eq⟩ := pow'; rw [eq]; exact Nat.two_pow_pos m
      rw [show max a.val 1 = a.val by omega] at even
      exact Nat.mod_eq_zero_of_dvd ((power_divides pow pow' le).trans (Nat.dvd_of_mod_eq_zero even))
    · simpa [bald_layout_bin_merge_finish.at_,hr] using upto

/-- The table of section `i` in the finished layout, after `rebase_ends`. -/
def MovedRows (starts : List Std.Usize) (final : List Row) (bases : List Std.U64) (i : Nat) (fr : BaldStage.Fragments) : Prop :=
  ∀ (k : Nat) (e : BaldStage.Row), fr.entries[k]? = some e → ∃ (s : Std.Usize) (row : Row) (base : Std.U64), starts[i]? = some s ∧ final[s.val + k]? = some row ∧
    bases[row.shard.val]? = some base ∧ e.in_off.val = row.in_off.val ∧ e.len.val = row.len.val ∧ e.out_off.val = row.out_off.val + base.val

/-- What `Computed` asks of a table in `CutUp.rows` and `rests`, for a name that begins at `first` and ends at `size` in its output section. -/
theorem grouped_computed {inputs : Inputs} {starts : List Std.Usize} {final : List Row} {records : List (List Rec)}
    {counts : List Std.U32} {scans : Nat → List FragStage} (recorded : Recorded records counts scans) (shelves : Shelves inputs starts final records)
    (n : Nat) {regions : Array Region 32#usize} (is : ∀ sh < 32, ∃ sz a, (shelves.sizes sh)[n]? = some sz ∧ (shelves.aligns sh)[n]? = some a ∧
      regions.val[sh]? = some (sz,a)) {first size : Nat} {bases : List Std.U64} (laid : Laid regions.val first bases 32 size) (distinct : Distinct (PairOf (σ := σ))) :
    ∃ q : BaldStage.Pool, ∀ (i : Nat) (c : Std.U32) (data : Slice Std.U8) (strings : Bool) (u : Nat) (al : Std.U64) (nm : Std.U32), counts[i]? = some c →
      Cut (σ := σ) data.val strings u true (scans i) data.val.length → inputs.name.val[i]? = some nm → nm.val = n → inputs.align.val[i]? = some al → (∃ m, al.val = 2^m) →
      ∀ fr, MovedRows starts final bases i fr → ∀ (k : Nat) (f : FragStage) (e : BaldStage.Row), (scans i)[k]? = some f → fr.entries[k]? = some e →
        e.in_off.val = startOf (scans i) k ∧ e.len.val = f.len.val ∧ ∃ sh out, e.out_off.val = q.bases sh + out ∧
          Rests q.stands (q.kept sh) al.val (fragment data (scans i) k f) out ∧ q.bases sh % al.val = 0 ∧ first ≤ q.bases sh ∧ q.bases sh + q.tops sh ≤ size := by
  obtain ⟨q,_,each⟩ := grouped_pool recorded shelves n is laid distinct
  refine ⟨q,fun i c data strings u al nm hc cut hn vn ha pow fr moved k f e at_ here => ?_⟩
  obtain ⟨sh,s,row,base,out,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := each i c data strings u al nm hc cut hn vn ha pow k f at_ (cut.pieces k f at_).1.some_
  obtain ⟨s',row',base',m1,m2,m3,m4,m5,m6⟩ := moved k e here
  rw [h1] at m1; cases m1
  rw [h2] at m2; cases m2
  rw [h5,h6] at m3; cases m3
  exact ⟨by rw [m4,h3],by rw [m5,h4],sh,out,by rw [m6,h7,h8]; omega,h9,by rw [h7]; exact h10,by rw [h7]; exact h11,by rw [h7]; exact h12⟩

#print axioms grouped_pool
#print axioms grouped_computed
end bald_layout_bin_merge_finish
