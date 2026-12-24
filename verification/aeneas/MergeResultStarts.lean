import MergeShardWindows

/-! Where the results of each table start. Together with scans whose shards lie in order
this gives every shard of every table its window (`Tabled`). -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- The number of results of a table, one for each fragment. -/
def slotsOf {n : Std.Usize} (scans : List (ScanSec n)) (id : MergeInputId) : Nat := ((scans[place id]?).map (·.frags.val.length)).getD 0

/-- Element j is the sum of the numbers before table j. The last one is the sum of all. -/
def SlotStarts (sizes : List Nat) (starts : List Std.Usize) : Prop :=
  starts.length = sizes.length + 1 ∧ ∀ (j : Nat) (s : Std.Usize), starts[j]? = some s → s.val = (sizes.take j).sum

theorem take_sum {l : List Nat} {j : Nat} {x : Nat} (at_ : l[j]? = some x) : (l.take (j+1)).sum = (l.take j).sum + x := by
  rw [List.take_add_one,at_,List.sum_append]
  simp

theorem take_most (l : List Nat) {a b : Nat} (le : a ≤ b) : (l.take a).sum ≤ (l.take b).sum := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [List.take_add,List.sum_append]
  exact Nat.le_add_right _ _

theorem take_total (l : List Nat) (a : Nat) : (l.take a).sum ≤ l.sum := by
  conv => rhs; rw [← List.take_append_drop a l]
  rw [List.sum_append]
  exact Nat.le_add_right _ _

theorem result_starts_sound {n : Std.Usize} (tables : Slice MergeInputId) (scans : Slice (ScanSec n))
    (here : ∀ id ∈ tables.val, place id < scans.val.length) (few : tables.val.length < Std.Usize.max)
    (room : (tables.val.map (slotsOf scans.val)).sum ≤ Std.Usize.max) :
    Ends (result_starts tables scans) fun r => SlotStarts (tables.val.map (slotsOf scans.val)) r.val := by
  unfold result_starts
  obtain ⟨one,run,wraps,_⟩ := Straight.plusSize (Slice.len tables) 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; simp; omega)
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter tables = ok ⟨tables,0⟩ := rfl
  simp only [run,wraps,lift,bind_ok,start]
  refine (push_returns (by simp [alloc.vec.Vec.with_capacity]; omega)).step fun first first_ => ?_
  have first_ := pushed first first_
  let sizes := tables.val.map (slotsOf scans.val)
  unfold result_starts_loop
  refine Ends.loops (fun x => ∃ k, x.1 = ⟨tables,k⟩ ∧ k ≤ tables.val.length ∧ x.2.2.val = (sizes.take k).sum ∧ SlotStarts (sizes.take k) x.2.1.val)
    (fun x => tables.val.length - x.1.i) ?_
    ⟨0,rfl,Nat.zero_le _,by simp,by dsimp only; rw [first_]; refine ⟨by simp [alloc.vec.Vec.with_capacity],fun j s at_ => ?_⟩
                                    (cases j <;> simp [alloc.vec.Vec.with_capacity] at at_); simp [← at_]⟩
  rintro ⟨it,starts,at_⟩ ⟨k,rfl,within,sum,done⟩
  dsimp only at sum done
  dsimp only [uncurry]
  unfold result_starts_loop.body
  refine (element_returns _).step fun x step => ?_
  obtain ⟨keep,stop,go⟩ := next_element x step
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have := (stop rfl).1
    dsimp only at this
    rw [List.take_of_length_le (by simpa [sizes] using this)] at done
    exact Ends.ret done
  | some id =>
    obtain ⟨at_id,fwd⟩ := go id rfl
    dsimp only at at_id fwd keep ⊢
    have lt := (List.getElem?_eq_some_iff.mp at_id).1
    refine Ends.step (index_place id) fun p p_ => ?_
    have inside := here id (List.mem_of_getElem? at_id)
    refine (read_slice (by omega)).step fun sec sec_ => ?_
    have sec_ := at_slice sec sec_
    rw [p_] at sec_
    have size : sizes[k]? = some sec.frags.val.length := by simp [sizes,at_id,slotsOf,sec_]
    have next := take_sum size
    have upto := (take_total sizes (k+1)).trans room
    obtain ⟨z,run,wraps,total⟩ := Straight.plusSize at_ (Slice.len sec.frags) (by have : sec.frags.length = sec.frags.val.length := rfl; simp only [Slice.len_val]; omega)
    simp only [Slice.len_val] at total
    simp only [run,wraps,lift,bind_ok]
    obtain ⟨long,each⟩ := done
    have long : starts.val.length = k + 1 := by rw [long,List.length_take]; simp [sizes]; omega
    refine (push_returns (by omega)).step fun starts1 more => ?_
    have more := pushed starts1 more
    refine Ends.ret ⟨⟨k+1,by cases rest; simp_all,lt,by dsimp only; rw [total,sum,next],?_⟩,by dsimp only; omega⟩
    dsimp only
    rw [more]
    refine ⟨by simp [sizes,long]; omega,fun j s at_j => ?_⟩
    rw [List.take_take]
    rcases Nat.lt_or_ge j (k+1) with old | new
    · rw [List.getElem?_append_left (by omega)] at at_j
      have := each j s at_j
      rwa [List.take_take,Nat.min_eq_left (by omega),← Nat.min_eq_left (show j ≤ k+1 by omega)] at this
    · have : j = k + 1 := by
        have := (List.getElem?_eq_some_iff.mp at_j).1
        simp [long] at this
        omega
      subst this
      rw [List.getElem?_append_right (by omega),long] at at_j
      simp at at_j
      rw [← at_j,Nat.min_self,total,sum,next]

/-- The windows of all shards, from these starts. -/
theorem tabled_of_starts {n : Std.Usize} {i : ShardInputs n} {shards : Nat} {starts : List Std.Usize}
    (found : ∀ id ∈ i.tables.val, ∃ sec ni align, i.scans.val[place id]? = some sec ∧ i.names.val[place id]? = some ni ∧
      i.aligns.val[place id]? = some align ∧ Ordered sec shards)
    (made : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) starts) (is : i.starts.val = starts) :
    Tabled i shards (i.tables.val.map (slotsOf i.scans.val)).sum := by
  subst is
  obtain ⟨long,each⟩ := made
  rw [List.length_map] at long
  have size {j : Nat} {id : MergeInputId} {sec : ScanSec n} (at_ : i.tables.val[j]? = some id) (scan_ : i.scans.val[place id]? = some sec) :
      (i.tables.val.map (slotsOf i.scans.val))[j]? = some sec.frags.val.length := by
    rw [List.getElem?_map,at_]
    simp [slotsOf,scan_]
  refine ⟨fun j id at_ => ?_,fun j j' id sec first first' less at_ scan_ one two => ?_⟩
  · obtain ⟨sec,ni,align,a,b,c,d⟩ := found id (List.mem_of_getElem? at_)
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have first : i.starts.val[j]? = some i.starts.val[j] := List.getElem?_eq_getElem (by omega)
    refine ⟨sec,ni,align,_,a,b,c,first,d,?_⟩
    rw [each j _ first,← take_sum (size at_ a)]
    exact take_total _ _
  · rw [each j _ one,each j' _ two,← take_sum (size at_ scan_)]
    exact take_most _ less

#print axioms result_starts_sound
#print axioms tabled_of_starts
end bald_layout_bin_merge_dedup
