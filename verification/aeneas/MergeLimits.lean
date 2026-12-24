import MergeDedupEnds
import MergeExactEnds
import MergeShelfEnds

/-! The limits of the shards. `countable` checks them once, for all merged sections together,
and the grouped route takes at most 128 MiB. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table
variable {σ : Type} [Foreign σ]

/-- The merged sections have this many fragments and bytes, and no larger alignment. -/
structure Bounded (fragments bytes align : Nat) : Prop where
  few : 8 * fragments < Std.Usize.max
  gaps : fragments * align < 2^62
  bytes : bytes < 2^62

theorem countable_sound (fragments : Std.Usize) (bytes align : Std.U64) :
    Ends (countable fragments bytes align) fun b => b = true → Bounded fragments.val bytes.val align.val := by
  have wide : (UScalar.cast .U64 fragments : Std.U64).val = fragments.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := fragments.hBounds; rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits]; omega)
  have product := Std.U64.checked_mul_bv_spec (UScalar.cast .U64 fragments) align
  have shift : 0 ≤ (62#i32 : Std.I32).val ∧ (62#i32 : Std.I32).toNat < 64 := ⟨by decide,by decide⟩
  have top : ((1#u64 : Std.U64).val <<< (62#i32 : Std.I32).toNat) % 2^64 = 2^62 := by decide
  obtain ⟨i,eighth,run⟩ : ∃ i : Std.Usize, 8 * i.val ≤ Std.Usize.max ∧ core.num.Usize.MAX / 8#usize = ok i := by
    have := Straight.result (Std.Usize.div_spec core.num.Usize.MAX (y := 8#usize) (by decide))
    obtain ⟨i,run,eq⟩ := this
    exact ⟨i,by rw [eq]; have : core.num.Usize.MAX.val = Std.Usize.max := by simp [core.num.Usize.MAX]
                have eight : (8#usize : Std.Usize).val = 8 := rfl
                rw [this,eight]; omega,run⟩
  obtain ⟨j,limit,run',run''⟩ : ∃ j : Std.U64, j.val = 2^62 ∧ (1#u64 : Std.U64) <<< (62#i32 : Std.I32) = ok j ∧
      Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 (62#i32 : Std.I32)) = j :=
    ⟨(⟨(1#u64 : Std.U64).bv <<< (62#i32 : Std.I32).toNat⟩ : Std.U64),by decide,Straight.shl (1#u64 : Std.U64) 62#i32 shift,Straight.shlU64 1#u64 62#i32 shift⟩
  unfold countable
  simp only [lift,bind_ok]
  cases o : Std.U64.checked_mul (UScalar.cast .U64 fragments) align with
  | none => exact Ends.ret (by simp)
  | some gaps =>
    rw [o] at product
    obtain ⟨_,product,_⟩ := product
    rw [wide] at product
    simp only [run,run',run'',bind_ok]
    split
    · rename_i few
      split
      · rename_i near
        refine Ends.ret fun yes => ?_
        have yes := of_decide_eq_true yes
        rw [UScalar.lt_equiv] at few near yes
        exact ⟨by omega,by omega,by omega⟩
      · exact Ends.ret (by simp)
    · exact Ends.ret (by simp)

/-- The most bytes that a section's fragments take in a shard. -/
theorem left_over_most {size : FragScan → Nat} {align most : Nat} (le : align ≤ most) (own : List FragScan) :
    left_over size align own 0 ≤ (own.map size).sum + own.length * most := by
  unfold left_over
  induction own with
  | nil => simp
  | cons f own ih =>
    simp only [List.drop_zero,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- So the ends of a shard stay in range (`merge_shard_sound`), whichever fragments it has. -/
theorem ends_counted {fragments bytes align : Nat} (all : Bounded fragments bytes align) {size : FragScan → Nat} (shares : List (List FragScan × Nat))
    (aligned : ∀ s ∈ shares, s.2 ≤ align) (some_ : (shares.map (·.1.length)).sum ≤ fragments) (inside : (shares.map fun s => (s.1.map size).sum).sum ≤ bytes) :
    (shares.map fun s => left_over size s.2 s.1 0).sum < 2^63 := by
  have most : (shares.map fun s => left_over size s.2 s.1 0).sum ≤ (shares.map fun s => (s.1.map size).sum).sum + (shares.map (·.1.length)).sum * align := by
    clear some_ inside
    induction shares with
    | nil => simp
    | cons s shares ih =>
      have one := left_over_most (size := size) (aligned s (List.mem_cons_self ..)) s.1
      have rest := ih fun s ms => aligned s (List.mem_cons_of_mem _ ms)
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  have := Nat.mul_le_mul_right align some_
  have := all.gaps
  have := all.bytes
  omega

/-- A new table takes all fragments. Bald makes room for at most three quarters of a shard's average. -/
theorem new_open {fragments bytes align : Nat} (all : Bounded fragments bytes align) (cap : Std.Usize) (small : 2 * cap.val ≤ fragments ∨ cap.val < 2^28) :
    Ends (Table.with_capacity cap) fun t => Open t fragments ∧ Among (fun _ => False) t.slots := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have few := all.few
  refine (capacity_ends cap (by omega)).imp fun t ⟨tidy,none_,blank,least,_,most⟩ => ⟨⟨tidy,by omega,by omega,by omega,by omega⟩,fun i s at_ => ?_⟩
  rw [blank] at at_
  have := (List.mem_replicate.mp (List.mem_of_getElem? at_)).2
  cases this

/-- What a shard has used of the limits, after `before` fragments with `spent` bytes. -/
def Used (fragments bytes align before spent : Nat) (top : Nat) : Prop := before ≤ fragments ∧ spent ≤ bytes ∧ top ≤ spent + before * align

theorem used_more {fragments bytes align before spent top : Nat} (used : Used fragments bytes align before spent top) {size : FragScan → Nat} {mine : Nat}
    {own : List FragScan} (le : mine ≤ align) (some_ : before + own.length ≤ fragments) (inside : spent + (own.map size).sum ≤ bytes) {top' : Nat}
    (most : top' ≤ top + left_over size mine own 0) : Used fragments bytes align (before + own.length) (spent + (own.map size).sum) top' := by
  have := left_over_most (size := size) le own
  obtain ⟨_,_,_⟩ := used
  refine ⟨some_,inside,?_⟩
  rw [Nat.add_mul]
  omega

theorem used_fits {fragments bytes align before spent top : Nat} (all : Bounded fragments bytes align) (used : Used fragments bytes align before spent top) :
    top < 2^63 := by
  obtain ⟨le,le',most⟩ := used
  have := Nat.mul_le_mul_right align le
  have := all.gaps
  have := all.bytes
  omega

/-- The merge of a section by hashes returns, and leaves the shard ready for the other fragments. -/
theorem hashed_ends_counted {S : Type} (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_) (hashable : Hashable (σ := σ))
    {fragments bytes most before spent : Nat} (all : Bounded fragments bytes most) (scanned : Bool) (own : Slice FragScan) (long : Slice LongFrag)
    (data : Slice Std.U8) (t : Table) (align start : Std.U64) (sink : S) (size : FragScan → Nat) (cuts : Cuts data long size own.val)
    (pow : ∃ k, align.val = 2^k) (le : align.val ≤ most) (later : Nat) (some_ : before + (own.val.length + later) ≤ fragments)
    (inside : spent + (own.val.map size).sum ≤ bytes) (used : Used fragments bytes most before spent start.val)
    (tab : Open t (own.val.length + later)) (more : open_ sink (own.val.length + later)) :
    ∃ output : Slice Cell, output.val.length = own.val.length ∧
      Ends (dedup_hashed (decide (align.val ≠ 1)) scanned sinks (own,long) data t output align start sink) fun r =>
        Open r.1 later ∧ Used fragments bytes most (before + own.val.length) (spent + (own.val.map size).sum) r.2.1.val ∧ open_ r.2.2 later := by
  have some_' : 0 < align.val := by obtain ⟨k,eq⟩ := pow; rw [eq]; exact Nat.two_pow_pos k
  have next {top' : Nat} := used_more used (own := own.val) (size := size) (top' := top') le (by omega) inside
  have few := all.few
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨output,same,_,ran⟩ := dedup_hashed_ends sinks takes hashable (decide (align.val ≠ 1)) scanned own long data t align start sink size cuts pow
    (by simp) (by simp; omega) (by omega) later tab (used_fits all (next (Nat.le_refl _))) more
  exact ⟨output,same,ran.imp fun r ⟨tab,most,more⟩ => ⟨tab,next most,more⟩⟩

/-- The same for the merge that compares bytes. -/
theorem exact_ends_counted {T S : Type} (inst : ExactTable T) (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_)
    {fragments bytes most before spent : Nat} (all : Bounded fragments bytes most) (own : Slice FragScan) (long : Slice LongFrag)
    (data : Slice Std.U8) {able : T → Nat → Prop} (finds : Finds inst data able) (t : T) (align start : Std.U64) (sink : S) (size : FragScan → Nat)
    (cuts : Cuts data long size own.val) (pow : ∃ k, align.val = 2^k) (le : align.val ≤ most) (later : Nat)
    (some_ : before + (own.val.length + later) ≤ fragments) (inside : spent + (own.val.map size).sum ≤ bytes)
    (used : Used fragments bytes most before spent start.val) (tab : able t (own.val.length + later)) (more : open_ sink (own.val.length + later)) :
    ∃ output : Slice ExactResult, output.val.length = own.val.length ∧
      Ends (dedup_exact (decide (align.val ≠ 1)) inst sinks (own,long) data t output align start sink) fun r =>
        able r.1 later ∧ Used fragments bytes most (before + own.val.length) (spent + (own.val.map size).sum) r.2.1.val ∧ open_ r.2.2 later := by
  have some_' : 0 < align.val := by obtain ⟨k,eq⟩ := pow; rw [eq]; exact Nat.two_pow_pos k
  have next {top' : Nat} := used_more used (own := own.val) (size := size) (top' := top') le (by omega) inside
  obtain ⟨output,same,_,ran⟩ := dedup_exact_ends inst sinks takes (decide (align.val ≠ 1)) own long data finds t align start sink size cuts pow
    (by simp) (by simp; omega) later tab (used_fits all (next (Nat.le_refl _))) more
  exact ⟨output,same,ran.imp fun r ⟨tab,most,more⟩ => ⟨tab,next most,more⟩⟩

/-- The grouped route takes sections of less than 128 MiB together, and an alignment has 32 bits, so `place_groups_ends` applies.
For the blocks of a linker script, `dedup_in_batches` calls `countable` instead. -/
theorem grouped_counted (inputs : bald_layout_bin_merge_grouped.Inputs) (rs : List bald_layout_bin_merge_grouped.Rec)
    (some_ : ∀ r ∈ rs, 0 < r.len.val) (small : (rs.map (·.len.val)).sum < 2^27) (even : ∀ al ∈ inputs.align.val, al.val < 2^32) :
    6 * rs.length + 16 < Std.Usize.max ∧ (rs.map (cost inputs)).sum < 2^63 := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have both : rs.length ≤ (rs.map (·.len.val)).sum ∧ (rs.map (cost inputs)).sum ≤ (rs.map (·.len.val)).sum + rs.length * 2^32 := by
    clear small
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨one,two⟩ := ih fun r mr => some_ r (List.mem_cons_of_mem _ mr)
      have pos := some_ r (List.mem_cons_self ..)
      have most : cost inputs r ≤ r.len.val + 2^32 := by
        unfold cost
        cases h : inputs.align.val[r.input.val]? with
        | none => simp
        | some al => have := even al (List.mem_of_getElem? h); simp; omega
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  omega

/-- `dedup_in_batches` calls `countable` for all its batches together. So `place_groups_ends` applies to each, for the records
of all batches up to it. -/
theorem batches_counted {fragments bytes most : Nat} (all : Bounded fragments bytes most)
    (rs : List (bald_layout_bin_merge_grouped.Inputs × bald_layout_bin_merge_grouped.Rec)) (some_ : rs.length ≤ fragments)
    (inside : (rs.map (·.2.len.val)).sum ≤ bytes) (even : ∀ r ∈ rs, ∀ al ∈ r.1.align.val, al.val ≤ most) :
    6 * rs.length + 16 < Std.Usize.max ∧ (rs.map fun r => cost r.1 r.2).sum < 2^63 := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have both : (rs.map fun r => cost r.1 r.2).sum ≤ (rs.map (·.2.len.val)).sum + rs.length * most := by
    clear some_ inside
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have rest := ih fun r mr => even r (List.mem_cons_of_mem _ mr)
      have one : cost r.1 r.2 ≤ r.2.len.val + most := by
        unfold cost
        cases h : r.1.align.val[r.2.input.val]? with
        | none => simp
        | some al => have := even r (List.mem_cons_self ..) al (List.mem_of_getElem? h); simpa using this
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have := Nat.mul_le_mul_right most some_
  have := all.few
  have := all.gaps
  have := all.bytes
  omega

#print axioms countable_sound
#print axioms ends_counted
#print axioms new_open
#print axioms hashed_ends_counted
#print axioms exact_ends_counted
#print axioms grouped_counted
#print axioms batches_counted
end bald_layout_bin_merge_dedup
