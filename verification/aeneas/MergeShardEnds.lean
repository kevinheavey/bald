import MergeShard
import MergeProbe

/-! That one shard of all merged sections is filled without a failure. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- The merge of table `k` returns. `able k m ends` is what holds after the first k tables, where the
output names end at `ends`. For the tables of Bald this comes from `dedup_hashed_ends` and `dedup_exact_ends`. -/
structure Steps {M : Type} {n : Std.Usize} (inst : SectionMerge M) (i : ShardInputs n) (sh : Std.Usize) (able : Nat → M → List Std.U64 → Prop) : Prop where
  merge : ∀ (k : Nat) (m : M) (ends : List Std.U64) (x : Share) (start slot : Std.Usize) (top : Std.U64), able k m ends → Takes i sh k x → x.own.val ≠ [] →
    start.val = x.start → slot.val = x.output → ends[slot.val]? = some top → Ends (inst.merge m slot (x.own,x.long) x.section start x.align top) fun r =>
      able (k+1) r.2 (ends.set slot.val r.1)
  skip : ∀ (k : Nat) (m : M) (ends : List Std.U64) (x : Share), able k m ends → Takes i sh k x → x.own.val = [] → able (k+1) m ends

theorem merge_shard_ends {M : Type} {n : Std.Usize} {inst : SectionMerge M} {sh : Std.Usize} {i : ShardInputs n} {able : Nat → M → List Std.U64 → Prop}
    (steps : Steps inst i sh able) (ends aligns : Slice Std.U64) (names : aligns.val.length = ends.val.length)
    (shares : ∀ j < i.tables.val.length, ∃ x, Takes i sh j x ∧ x.start ≤ Std.Usize.max ∧ x.output < ends.val.length) (m : M) (start : able 0 m ends.val) :
    Ends (merge_shard inst sh i ends aligns m) fun r => able i.tables.val.length r.2.2 r.1.val := by
  unfold merge_shard
  dsimp only
  unfold merge_shard_loop
  refine Ends.loops (fun x => ∃ k, k ≤ i.tables.val.length ∧ x.1.start.val = k ∧ x.1.end.val = i.tables.val.length ∧
      x.2.1.val.length = ends.val.length ∧ x.2.2.1.val.length = ends.val.length ∧ able k x.2.2.2 x.2.1.val) (fun x => i.tables.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,by simp,rfl,names,start⟩
  rintro ⟨range,ends1,aligns1,m⟩ ⟨k,within,at_,stop,long,long',can⟩
  dsimp only at at_ stop long long' can
  unfold merge_shard_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = i.tables.val.length := by have := over rfl; omega
    exact Ends.ret can
  | some table =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    obtain ⟨x,takes,near,inside⟩ := shares k (by omega)
    obtain ⟨id,first,offset,ni,id_,section_,part_,first_,begins,ni_,name_,align_⟩ := id takes
    refine (read_slice (by omega)).step fun id' got_ => ?_
    have got_ := at_slice id' got_
    rw [at_,id_] at got_
    cases got_
    refine Ends.step (index_place id) fun «section» same_ => ?_
    obtain rfl : x.section = «section» := UScalar.eq_of_val_eq (by omega)
    simp only [part_,bind_ok,uncurry]
    refine Returns.step (m := core.slice.Slice.is_empty x.own) ⟨_,rfl⟩ fun b b_ => ?_
    have b_ := empty_iff x.own b b_
    cases b with
    | true =>
      simp only [ite_true]
      exact Ends.ret ⟨⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,long,long',steps.skip k m _ x can takes (b_.mp rfl)⟩,by dsimp only; omega⟩
    | false =>
      have some_ : x.own.val ≠ [] := fun h => by have := b_.mpr h; cases this
      simp only [Bool.false_eq_true,ite_false]
      refine (read_slice (List.getElem?_eq_some_iff.mp ni_).1).step fun ni' got_ => ?_
      have got_ := at_slice ni' got_
      rw [ni_] at got_
      cases got_
      refine Ends.step (mid := fun slot : Std.Usize => slot.val = ni.val) ⟨_,rfl,small_size ni⟩ fun slot slot_ => ?_
      refine (read_slice (List.getElem?_eq_some_iff.mp align_).1).step fun align got_ => ?_
      have got_ := at_slice align got_
      rw [align_] at got_
      cases got_
      refine (read_slice (by omega)).step fun old _ => ?_
      simp only [lift,bind_ok]
      refine (write_slice (by omega)).step fun aligns2 set_ => ?_
      have set_ := set_slice aligns2 set_
      refine (read_slice (by rw [at_]; exact (List.getElem?_eq_some_iff.mp first_).1)).step fun first' got_ => ?_
      have got_ := at_slice first' got_
      rw [at_,first_] at got_
      cases got_
      obtain ⟨start,run,wraps,sum⟩ := Straight.plusSize first offset (by omega)
      simp only [run,wraps,bind_ok]
      refine (read_slice (by omega)).step fun top top_ => ?_
      have top_ := at_slice top top_
      refine Ends.step (steps.merge k m _ x start slot top can takes some_ (by omega) (by omega) top_) fun r can' => ?_
      obtain ⟨top1,m1⟩ := r
      dsimp only at can' ⊢
      refine (write_slice (by omega)).step fun ends2 put_ => Ends.ret ?_
      have put_ := set_slice ends2 put_
      exact ⟨⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,by dsimp only; rw [put_.2,List.length_set]; exact long,
        by dsimp only; rw [set_.2,List.length_set]; exact long',by dsimp only; rw [put_.2]; exact can'⟩,by dsimp only; omega⟩

#print axioms merge_shard_ends
end bald_layout_bin_merge_dedup
