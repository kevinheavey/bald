import MergeDedupEnds
import MergeExactEnds

/-! One limit is enough for a shard: fewer than 2^29 fragments. Bald does not check
it. Such a shard needs over 12 GiB for its records alone. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table
variable {σ : Type} [Foreign σ]

/-- `is_mergeable` takes sections below 4 GiB, and the parser takes alignments below 4 GiB, so up to 2^31. -/
theorem left_over_few {size : FragScan → Nat} {align : Nat} (even : align ≤ 2^31) : ∀ {own : List FragScan}, (∀ f ∈ own, size f < 2^32) →
    left_over size align own 0 ≤ own.length * (3 * 2^31)
  | [], _ => by simp [left_over]
  | f :: own, small => by
    have := left_over_few even (own := own) fun g mg => small g (List.mem_cons_of_mem _ mg)
    have := small f (List.mem_cons_self ..)
    unfold left_over at *
    simp only [List.drop_zero,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- A new table takes that many fragments. -/
theorem new_open (n cap : Std.Usize) (few : n.val < 2^29) (small : cap.val < 2^28) : Ends (Table.with_capacity cap) fun t =>
    Open t n.val ∧ Among (fun _ => False) t.slots := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  refine (capacity_ends cap (by omega)).imp fun t ⟨tidy,none_,blank,least,_,most⟩ => ⟨⟨tidy,by omega,by omega,by omega,by omega⟩,fun i s at_ => ?_⟩
  rw [blank] at at_
  have := (List.mem_replicate.mp (List.mem_of_getElem? at_)).2
  cases this

/-- The merge by hashes, with this one limit. -/
theorem hashed_ends_few {S : Type} (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_) (hashable : Hashable (σ := σ))
    (check scanned : Bool) (own : Slice FragScan) (long : Slice LongFrag) (data : Slice Std.U8) (t : Table) (align start : Std.U64) (sink : S)
    (size : FragScan → Nat) (cuts : Cuts data long size own.val) (small : ∀ f ∈ own.val, size f < 2^32) (pow : ∃ k, align.val = 2^k) (even : align.val ≤ 2^31)
    (is : check = decide (align.val ≠ 1)) (before_ : Nat) (few : before_ + own.val.length < 2^29) (spent : start.val ≤ before_ * (3 * 2^31))
    (tab : Open t own.val.length) (more : open_ sink own.val.length) :
    ∃ output : Slice Cell, output.val.length = own.val.length ∧
      Ends (dedup_hashed check scanned sinks (own,long) data t output align start sink) fun r => Open r.1 0 ∧ open_ r.2.2 0 := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have bound_ := left_over_few even small
  have some_ : 0 < align.val := by obtain ⟨k,eq⟩ := pow; rw [eq]; exact Nat.two_pow_pos k
  exact dedup_hashed_ends sinks takes hashable check scanned own long data t align start sink size cuts pow (fun h => by simpa [is] using h)
    (fun h => by have : align.val ≠ 1 := by simpa [is] using h
                 omega) (by omega) tab (by omega) more

#print axioms left_over_few
#print axioms new_open
#print axioms hashed_ends_few
end bald_layout_bin_merge_dedup
