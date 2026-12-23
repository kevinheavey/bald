import ShardRegions
import MergeStage
import MergeSections

/-! From the per-section route to `Computed`, as `MergeStageGrouped` does for the
grouped one. An output name gets a `Pool` with what its shards keep, whether they
compare bytes or hashes. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_dedup (Bytes startOf Rests Distinct Owned Book RowAt)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)

/-- What the shards keep of one output name, laid out by `lay_shards`. -/
def poolOf {K : Type} (stands : K → Bytes → Prop) (distinct : Distinct stands) (kept : Nat → List (Owned K)) {shards : Std.Usize}
    {regions : List Region} {bases : List Std.U64} {first size : Nat} (length : regions.length = shards.val)
    (books : ∀ s, Book (kept s) (at_ (·.1.val) regions s)) (laid : Laid regions first bases shards.val size) : BaldStage.Pool :=
  ⟨K,stands,kept,at_ (·.1.val) regions,at_ (·.val) bases,distinct,books,laid_apart length laid⟩

/-- A shard that keeps a fragment has a place in the output section, aligned as the fragment's section asks. -/
theorem pool_room {K : Type} {stands : K → Bytes → Prop} {distinct : Distinct stands} {kept : Nat → List (Owned K)} {shards : Std.Usize}
    {regions : List Region} {bases : List Std.U64} {first size : Nat} {length : regions.length = shards.val}
    {books : ∀ s, Book (kept s) (at_ (·.1.val) regions s)} {laid : Laid regions first bases shards.val size}
    {sh al out : Nat} {r : Region} {bytes : Bytes} (lt : sh < shards.val) (region : regions[sh]? = some r) (rests : Rests stands (kept sh) al bytes out)
    (some_ : 0 < bytes.length) (pow : ∃ m, al = 2^m) (pow' : ∃ m, r.2.val = 2^m) (le : al ≤ r.2.val) :
    let q := poolOf stands distinct kept length books laid
    ∃ base, bases[sh]? = some base ∧ q.bases sh = base.val ∧ q.bases sh % al = 0 ∧ first ≤ q.bases sh ∧ q.bases sh + q.tops sh ≤ size ∧
      out + base.val + bytes.length ≤ size := by
  have below := rests.below (books sh)
  simp only [at_,region,Option.map_some,Option.getD_some] at below
  obtain ⟨base,here,_,far⟩ := laid.each sh r lt region
  obtain ⟨from_,even,upto⟩ := far (by omega)
  have big : 0 < r.2.val := by obtain ⟨m,eq⟩ := pow'; rw [eq]; exact Nat.two_pow_pos m
  rw [Nat.max_eq_left big] at even
  have divides : al ∣ r.2.val := by
    obtain ⟨a,rfl⟩ := pow
    obtain ⟨b,eq⟩ := pow'
    rw [eq] at le ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)
  refine ⟨base,here,by simp [poolOf,at_,here],?_,?_,?_,by omega⟩
  · simp only [poolOf,at_,here,Option.map_some,Option.getD_some]
    exact Nat.mod_eq_zero_of_dvd (divides.trans (Nat.dvd_of_mod_eq_zero even))
  · simpa [poolOf,at_,here] using from_
  · simpa [poolOf,at_,here,region] using upto

/-- The row that a finished table has, if it is made with the bases or gets them from `rebase`. -/
def Finished (bases : List Std.U64) (row : bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag) (made : Nat) (e : BaldStage.Row) : Prop :=
  e.in_off.val = row.in_off.val ∧ e.len.val = row.len.val ∧ ∃ base, bases[row.shard.val]? = some base ∧ e.out_off.val + made = row.out_off.val + base.val

/-- What `Computed` asks of a row in `CutUp.rows` and `rests`. `made` is the base that the table was expanded with:
that of the shard for a table that is made late, and zero for the others. -/
theorem section_computed {K : Type} {stands : K → Bytes → Prop} {distinct : Distinct stands} {kept : Nat → List (Owned K)} {shards : Std.Usize}
    {regions : List Region} {bases : List Std.U64} {first size : Nat} {length : regions.length = shards.val}
    {books : ∀ s, Book (kept s) (at_ (·.1.val) regions s)} {laid : Laid regions first bases shards.val size}
    {st : List FragStage} {g : FragStage → Nat} {k : Nat} {f : FragStage} {row : bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag}
    {made out al : Nat} {bytes : Bytes} {r : Region} (lt : g f < shards.val) (region : regions[g f]? = some r) (rests : Rests stands (kept (g f)) al bytes out)
    (some_ : 0 < bytes.length) (pow : ∃ m, al = 2^m) (pow' : ∃ m, r.2.val = 2^m) (le : al ≤ r.2.val)
    (here : RowAt st g k f row made out) {e : BaldStage.Row} (finished : Finished bases row made e) :
    let q := poolOf stands distinct kept length books laid
    e.in_off.val = startOf st k ∧ e.len.val = f.len.val ∧ ∃ sh out, e.out_off.val = q.bases sh + out ∧ Rests q.stands (q.kept sh) al bytes out ∧
      q.bases sh % al = 0 ∧ first ≤ q.bases sh ∧ q.bases sh + q.tops sh ≤ size := by
  obtain ⟨base,is,same,even,from_,upto,_⟩ := pool_room (distinct := distinct) (length := length) (books := books) (laid := laid) lt region rests some_ pow pow' le
  obtain ⟨start,len,base',is',place⟩ := finished
  rw [here.shard,is] at is'
  cases is'
  exact ⟨start.trans here.start,by rw [len,here.length],g f,out,by rw [same]; have := here.place; omega,rests,even,from_,upto⟩

#print axioms pool_room
#print axioms section_computed
end bald_layout_bin_merge_finish
