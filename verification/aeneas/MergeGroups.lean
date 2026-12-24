import MergeJoin
import MergeSplit
import MergeEnds

/-! The grouped route sorts the records of several sections by shard at once, and
numbers the fragments of all sections. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- What a scan reports of a record's fragment. -/
def stage (r : Rec) : FragStage := ⟨r.h,r.h2,r.len⟩

/-- The shard of a record. -/
def shardOfRec (r : Rec) : Nat := shardOf 32 (stage r)

theorem stage_at {rs : List Rec} {k : Nat} {r : Rec} (at_ : rs[k]? = some r) : (rs.map stage)[k]? = some (stage r) := by
  rw [List.getElem?_map,at_]; rfl

theorem rec_shard (r : Rec) : Gives (shard_of 32#usize r.h) fun x => x.val = shardOfRec r := shard_value 32#usize (stage r) (by decide)

theorem rec_small (r : Rec) : shardOfRec r < 32 := shard_small 32 (stage r) (by decide)

/-- A slice's iterator with the element that it gives. -/
theorem into_slice {T : Type} (s : Slice T) (it : core.slice.iter.Iter T)
    (ran : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok it) : it = ⟨s,0⟩ := by
  have : ok ⟨s,0⟩ = ok it := ran
  simpa using this.symm

theorem counts_sound (records : Slice Rec) (small : records.val.length < 2^32) :
    Ends (place_records_loop0 ⟨records,0⟩ (Array.repeat 33#usize 0#u32)) fun off =>
      (∃ o, off.val[0]? = some o ∧ o.val = 0) ∧ ∀ s : Nat, s < 32 → ∃ o, off.val[s+1]? = some o ∧
        o.val = before (shardOf 32) (records.val.map stage) s records.val.length := by
  unfold place_records_loop0
  refine Ends.loops (fun x : core.slice.iter.Iter Rec × Array Std.U32 33#usize => ∃ k, x.1 = ⟨records,k⟩ ∧ k ≤ records.val.length ∧
      (∃ o, x.2.val[0]? = some o ∧ o.val = 0) ∧ ∀ s : Nat, s < 32 → ∃ o, x.2.val[s+1]? = some o ∧
        o.val = before (shardOf 32) (records.val.map stage) s k) (fun x => records.val.length - x.1.i) ?_
    ⟨0,rfl,Nat.zero_le _,⟨0#u32,by simp [Array.repeat],rfl⟩,fun s lt => ⟨0#u32,by
      show (List.replicate 33 0#u32)[s+1]? = _
      rw [List.getElem?_replicate,ite_eq_left (by omega)],rfl⟩⟩
  rintro ⟨it,off⟩ ⟨k,rfl,within,zero,counts⟩
  dsimp only at zero counts
  dsimp only [uncurry]
  unfold place_records_loop0.body
  refine (element_returns _).step fun x next => ?_
  obtain ⟨keep,stop,go⟩ := next_element x next
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have := (stop rfl).1
    dsimp only at this
    obtain rfl := le_antisymm within this
    refine Ends.ret ?_
    exact ⟨zero,counts⟩
  | some r =>
    obtain ⟨at_,fwd⟩ := go r rfl
    dsimp only at at_ fwd keep ⊢
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have wide : off.val.length = 33 := off.property
    refine (shard_returns 32#usize r.h (by decide)).step fun i shard => ?_
    have shard := rec_shard r i shard
    have low := rec_small r
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨j,run,wraps,sum⟩ := Straight.plusSize i 1#usize (by scalar_tac)
    simp only [run,wraps,lift,bind_ok]
    refine (read_array (by omega)).step fun c idx => ?_
    have idx := at_array c idx
    obtain ⟨c',hc,vc⟩ := counts _ low
    rw [show j.val = shardOfRec r + 1 by omega,hc] at idx
    cases idx
    have few := before_le (shardOf 32) (records.val.map stage) (shardOfRec r) k
    obtain ⟨z,run',wraps',sum'⟩ := Straight.plus32 c 1#u32 (by have : (1#u32 : Std.U32).val = 1 := rfl; scalar_tac)
    simp only [run',wraps',lift,bind_ok]
    refine (write_array (by omega)).step fun a set_ => Ends.ret ?_
    obtain ⟨room_,seta⟩ := set_array a set_
    refine ⟨⟨k+1,by cases rest; simp_all,lt,?_,fun s small_ => ?_⟩,by dsimp only; omega⟩
    · obtain ⟨o,ho,vo⟩ := zero
      exact ⟨o,by dsimp only; rw [seta,List.getElem?_set_ne (by omega)]; exact ho,vo⟩
    · dsimp only
      rw [seta,List.getElem?_set,before_step (stage_at at_),show j.val = shardOfRec r + 1 by omega]
      by_cases eq : shardOfRec r = s
      · subst eq
        refine ⟨z,by rw [ite_eq_left rfl,ite_eq_left (by rw [show shardOfRec r + 1 = j.val by omega]; exact room_)],?_⟩
        rw [show shardOf 32 (stage r) = shardOfRec r from rfl,ite_eq_left rfl]
        have : (1#u32 : Std.U32).val = 1 := rfl
        omega
      · obtain ⟨o,ho,vo⟩ := counts s small_
        refine ⟨o,by rw [ite_eq_right (by omega)]; exact ho,?_⟩
        rw [show shardOf 32 (stage r) = shardOfRec r from rfl,ite_eq_right eq]
        exact vo

theorem sums_sound (st : List FragStage) (small : st.length < 2^32) (off : Array Std.U32 33#usize) (zero : ∃ o, off.val[0]? = some o ∧ o.val = 0)
    (counts : ∀ s : Nat, s < 32 → ∃ o, off.val[s+1]? = some o ∧ o.val = before (shardOf 32) st s st.length) :
    Ends (place_records_loop1 ⟨0#usize,32#usize⟩ off) fun off =>
      ∀ s : Nat, s ≤ 32 → ∃ o, off.val[s]? = some o ∧ o.val = below (shardOf 32) st st.length s := by
  unfold place_records_loop1
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Array Std.U32 33#usize => x.1.end = 32#usize ∧ x.1.start.val ≤ 32 ∧
    (∀ s : Nat, s ≤ x.1.start.val → ∃ o, x.2.val[s]? = some o ∧ o.val = below (shardOf 32) st st.length s) ∧
    ∀ s : Nat, x.1.start.val ≤ s → s < 32 → ∃ o, x.2.val[s+1]? = some o ∧ o.val = before (shardOf 32) st s st.length)
    (fun x => 32 - x.1.start.val) ?_
    ⟨rfl,Nat.zero_le _,fun s le => ?_,fun s _ lt => counts s lt⟩
  swap
  · obtain rfl : s = 0 := Nat.le_zero.mp le
    exact zero
  rintro ⟨iter,off⟩ ⟨ends,within,sums,rest⟩
  dsimp only at ends within sums rest
  dsimp only [uncurry]
  unfold place_records_loop1.body
  have full : (32#usize : Std.Usize).val = 32 := rfl
  refine (range_returns _).step fun x next => ?_
  obtain ⟨stop,go⟩ := next_range x next
  obtain ⟨o,iter1⟩ := x
  cases o with
  | none =>
    have : 32 ≤ iter.start.val := by have := stop rfl; rw [ends] at this; exact this
    refine Ends.ret ?_
    exact fun s le => sums s (by omega)
  | some sh =>
    obtain ⟨rfl,lt,fwd,ends'⟩ := go _ rfl
    dsimp only at fwd ends' ⊢
    rw [ends,full] at lt
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have wide : off.val.length = 33 := off.property
    refine (read_array (by omega)).step fun i first => ?_
    obtain ⟨j,run,wraps,sum⟩ := Straight.plusSize iter.start 1#usize (by scalar_tac)
    simp only [run,wraps,lift,bind_ok]
    refine (read_array (by omega)).step fun i1 second => ?_
    have first := at_array i first
    have second := at_array i1 second
    obtain ⟨o,ho,vo⟩ := sums _ (le_refl _)
    obtain ⟨c,hc,vc⟩ := rest _ (le_refl _) lt
    rw [ho] at first; cases first
    rw [show j.val = iter.start.val + 1 by omega,hc] at second; cases second
    have most := below_all (shardOf 32) st (iter.start.val+1) st.length (le_refl _)
    have added : below (shardOf 32) st st.length (iter.start.val+1) = i.val + i1.val := by rw [vo,vc]; rfl
    obtain ⟨z,run',wraps',sum'⟩ := Straight.plus32 i1 i (by scalar_tac)
    simp only [run',wraps',lift,bind_ok]
    refine (write_array (by omega)).step fun a set_ => Ends.ret ?_
    obtain ⟨room_,seta⟩ := set_array a set_
    refine ⟨⟨ends'.trans ends,by dsimp only; omega,fun s le => ?_,fun s lo hi => ?_⟩,by dsimp only; omega⟩
    · dsimp only at le ⊢
      rw [seta,List.getElem?_set]
      by_cases eq : j.val = s
      · subst eq
        refine ⟨z,by rw [ite_eq_left rfl,ite_eq_left room_],?_⟩
        rw [show j.val = iter.start.val + 1 by omega,added]
        omega
      · rw [ite_eq_right eq]
        exact sums s (by omega)
    · dsimp only at lo ⊢
      rw [seta,List.getElem?_set_ne (by omega)]
      exact rest s (by omega) hi

/-- Each record has a place of its own in the run of its shard, in input order. -/
theorem place_records_sound (records placed : Slice Rec) (len : placed.val.length = records.val.length) (small : records.val.length < 2^32) :
    Ends (place_records records placed) fun r => r.2.val.length = records.val.length ∧
      (∀ s : Nat, s ≤ 32 → ∃ o, r.1.val[s]? = some o ∧ o.val = below (shardOf 32) (records.val.map stage) records.val.length s) ∧
      ∀ (k : Nat) (x : Rec), records.val[k]? = some x → r.2.val[spot (shardOf 32) (records.val.map stage) k (stage x)]? = some x := by
  have length : (records.val.map stage).length = records.val.length := List.length_map _
  unfold place_records
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter records = ok ⟨records,0⟩ := rfl
  dsimp only
  unfold SHARDS
  rw [start,bind_ok]
  refine Ends.step (counts_sound records small) fun off1 ⟨zero,counts⟩ => ?_
  refine Ends.step (sums_sound (records.val.map stage) (by rw [length]; exact small) off1 zero (by rw [length]; exact counts)) fun off sums => ?_
  rw [length] at sums
  rw [bind_ok]
  have done_ : Ends (place_records_loop2 ⟨records,0⟩ placed off) fun p => p.val.length = records.val.length ∧ ∀ (k : Nat) (x : Rec), records.val[k]? = some x →
      p.val[spot (shardOf 32) (records.val.map stage) k (stage x)]? = some x := by
    unfold place_records_loop2
    refine Ends.loops (post := fun p : Slice Rec => p.val.length = records.val.length ∧ ∀ (k : Nat) (x : Rec), records.val[k]? = some x →
        p.val[spot (shardOf 32) (records.val.map stage) k (stage x)]? = some x)
      (fun x : core.slice.iter.Iter Rec × Slice Rec × Array Std.U32 33#usize => ∃ k, x.1 = ⟨records,k⟩ ∧ k ≤ records.val.length ∧
        x.2.1.val.length = records.val.length ∧
        (∀ (j : Nat) (y : Rec), j < k → records.val[j]? = some y → x.2.1.val[spot (shardOf 32) (records.val.map stage) j (stage y)]? = some y) ∧
        ∀ s : Nat, s < 32 → ∃ o, x.2.2.val[s]? = some o ∧
          o.val = below (shardOf 32) (records.val.map stage) records.val.length s + before (shardOf 32) (records.val.map stage) s k) (fun x => records.val.length - x.1.i) ?_
      ⟨0,rfl,Nat.zero_le _,len,fun j y lt => absurd lt (Nat.not_lt_zero _),fun s lt => sums s (by omega)⟩
    rintro ⟨it,now,next⟩ ⟨k,rfl,within,size,filled,cursor⟩
    dsimp only at size filled cursor
    dsimp only [uncurry]
    unfold place_records_loop2.body
    refine (element_returns _).step fun x step => ?_
    obtain ⟨keep,stop,go⟩ := next_element x step
    obtain ⟨o,rest⟩ := x
    cases o with
    | none =>
      have := (stop rfl).1
      dsimp only at this
      refine Ends.ret ?_
      exact ⟨size,fun j y at_ => filled j y (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) at_⟩
    | some r =>
      obtain ⟨at_,fwd⟩ := go r rfl
      dsimp only at at_ fwd keep ⊢
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      refine (shard_returns 32#usize r.h (by decide)).step fun s shard => ?_
      have shard := rec_shard r s shard
      have low := rec_small r
      have wide : next.val.length = 33 := next.property
      refine (read_array (by omega)).step fun i idx => ?_
      have idx := at_array i idx
      obtain ⟨c,hc,vc⟩ := cursor _ low
      rw [shard,hc] at idx
      cases idx
      have where_ : i.val = spot (shardOf 32) (records.val.map stage) k (stage r) := by
        rw [vc]; unfold spot; rw [length]; rfl
      simp only [lift,bind_ok]
      have ends := spot_end (g := shardOf 32) (stage_at at_)
      have := below_all (shardOf 32) (records.val.map stage) (shardOf 32 (stage r) + 1) _ (le_refl _)
      rw [length] at ends this
      refine (write_slice (by rw [small_size,where_]; omega)).step fun now1 put => ?_
      obtain ⟨room_,put⟩ := set_slice now1 put
      rw [small_size,where_] at room_ put
      obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 i 1#u32 (by have : (1#u32 : Std.U32).val = 1 := rfl; scalar_tac)
      simp only [run,wraps,lift,bind_ok]
      refine (write_array (by omega)).step fun a set_ => Ends.ret ?_
      obtain ⟨room',seta⟩ := set_array a set_
      refine ⟨⟨k+1,by cases rest; simp_all,lt,by dsimp only; rw [put,List.length_set]; exact size,fun j y less aj => ?_,fun t small_ => ?_⟩,by dsimp only; omega⟩
      · dsimp only
        rw [put,List.getElem?_set]
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
        · rw [ite_eq_right (Ne.symm (spot_apart less (stage_at aj) (stage_at at_)))]
          exact filled j y less aj
        · rw [at_] at aj
          cases aj
          rw [ite_eq_left rfl,ite_eq_left room_]
      · dsimp only
        obtain ⟨o,ho,vo⟩ := cursor t small_
        rw [seta,shard,List.getElem?_set,before_step (stage_at at_)]
        by_cases eq : shardOfRec r = t
        · subst eq
          rw [hc] at ho
          cases ho
          refine ⟨z,by rw [ite_eq_left rfl,ite_eq_left (by rw [← shard]; exact room')],?_⟩
          rw [show shardOf 32 (stage r) = shardOfRec r from rfl,ite_eq_left rfl]
          have : (1#u32 : Std.U32).val = 1 := rfl
          omega
        · refine ⟨o,by rw [ite_eq_right eq]; exact ho,?_⟩
          rw [show shardOf 32 (stage r) = shardOfRec r from rfl,ite_eq_right eq]
          exact vo
  refine Ends.step done_ fun out ⟨size,filled⟩ => Ends.ret ?_
  exact ⟨size,sums,filled⟩

/-- A group holds these records, sorted by shard. -/
structure Sorted (records : List Rec) (g : Group) : Prop where
  small : records.length < 2^32
  size : g.records.val.length = records.length
  offsets : ∀ s : Nat, s ≤ 32 → ∃ o, g.offsets.val[s]? = some o ∧ o.val = below (shardOf 32) (records.map stage) records.length s
  placed : ∀ (k : Nat) (x : Rec), records[k]? = some x → g.records.val[spot (shardOf 32) (records.map stage) k (stage x)]? = some x

/-- Every place in a group belongs to one of its records. -/
theorem Sorted.from_ {records : List Rec} {g : Group} (h : Sorted records g) {i : Nat} (lt : i < records.length) :
    ∃ (k : Nat) (x : Rec), records[k]? = some x ∧ spot (shardOf 32) (records.map stage) k (stage x) = i := by
  have length : (records.map stage).length = records.length := List.length_map _
  let f (k : Fin records.length) : Fin records.length := ⟨spot (shardOf 32) (records.map stage) k.val (stage records[k.val]),by
    have := spot_end (g := shardOf 32) (stage_at (List.getElem?_eq_getElem k.isLt))
    have := below_all (shardOf 32) (records.map stage) (shardOf 32 (stage records[k.val]) + 1) _ (le_refl _)
    omega⟩
  have inj : Function.Injective f := by
    intro a b eq
    have eq : spot (shardOf 32) (records.map stage) a.val (stage records[a.val]) = spot (shardOf 32) (records.map stage) b.val (stage records[b.val]) :=
      congrArg Fin.val eq
    have one := stage_at (List.getElem?_eq_getElem a.isLt)
    have two := stage_at (List.getElem?_eq_getElem b.isLt)
    rcases Nat.lt_trichotomy a.val b.val with lt | same | lt
    · exact absurd eq (spot_apart lt one two)
    · exact Fin.ext same
    · exact absurd eq.symm (spot_apart lt two one)
  obtain ⟨k,eq⟩ := Finite.injective_iff_surjective.mp inj ⟨i,lt⟩
  exact ⟨k.val,records[k.val],List.getElem?_eq_getElem k.isLt,congrArg Fin.val eq⟩

theorem vec_range {T : Type} {v : alloc.vec.Vec T} {a b : Std.Usize} :
    Gives (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }) fun s =>
      a.val ≤ b.val ∧ b.val ≤ v.val.length ∧ s.val = (v.val.drop a.val).take (b.val - a.val) := by
  intro s ran
  have same : v.slice.val = v.val := rfl
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · rename_i h
    have := (show _ = s by simpa using ran)
    subst this
    exact ⟨h.1,by simpa [same] using h.2,by simp [List.slice,List.take_drop,same]⟩
  · simp at ran

theorem vec_range_returns {T : Type} {v : alloc.vec.Vec T} {a b : Std.Usize} (lo : a.val ≤ b.val) (hi : b.val ≤ v.val.length) :
    Returns (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }) := by
  have same : v.slice.val = v.val := rfl
  unfold Returns
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · exact ⟨_,rfl⟩
  · rename_i no
    exact absurd ⟨lo,by simpa [same] using hi⟩ no

/-- The run of a shard has exactly the records of that shard. -/
theorem shard_run {records : List Rec} {g : Group} (h : Sorted records g) (s : Std.Usize) (lt : s.val < 32) :
    Ends (Group.shard g s) fun run => ∀ x, x ∈ run.val ↔ x ∈ records ∧ shardOfRec x = s.val := by
  have length : (records.map stage).length = records.length := List.length_map _
  unfold Group.shard
  obtain ⟨o,ho,vo⟩ := h.offsets s.val (by omega)
  obtain ⟨p,hp,vp⟩ := h.offsets (s.val+1) (by omega)
  refine (read_array (List.getElem?_eq_some_iff.mp ho).1).step fun i first => ?_
  have first := at_array i first
  rw [ho] at first; cases first
  obtain ⟨j,run,wraps,sum⟩ := Straight.plusSize s 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; scalar_tac)
  have sum : j.val = s.val + 1 := sum
  simp only [run,wraps,lift,bind_ok]
  refine (read_array (by rw [sum]; exact (List.getElem?_eq_some_iff.mp hp).1)).step fun i second => ?_
  have second := at_array i second
  rw [sum,hp] at second; cases second
  have least : o.val ≤ p.val := by rw [vo,vp]; exact below_mono _ _ _ (Nat.le_succ _)
  have most : p.val ≤ g.records.val.length := by rw [vp,h.size,← length]; exact below_all _ _ _ _ (le_refl _)
  refine Returns.ends (vec_range_returns (by rw [small_size,small_size]; exact least) (by rw [small_size]; exact most)) ?_
  intro out ran
  obtain ⟨_,inside,eq⟩ := vec_range out ran
  rw [small_size] at inside
  rw [small_size,small_size] at eq
  intro x
  rw [eq]
  constructor
  · intro mx
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mx
    have small : i < p.val - o.val := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rw [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt small,List.getElem?_drop] at at_
    have room_ := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨k,y,ak,where_⟩ := h.from_ (i := o.val + i) (by rw [← h.size]; exact room_)
    have := h.placed k y ak
    rw [where_,at_] at this
    cases this
    refine ⟨List.mem_of_getElem? ak,?_⟩
    have ends := spot_end (g := shardOf 32) (stage_at ak)
    have starts : below (shardOf 32) (records.map stage) (records.map stage).length (shardOfRec x) ≤ o.val + i := by
      rw [← where_]; exact Nat.le_add_right _ _
    rw [length] at ends starts
    rw [where_] at ends
    by_contra other
    rcases Nat.lt_or_gt_of_ne other with less | more
    · have := below_mono (shardOf 32) (records.map stage) records.length (show shardOfRec x + 1 ≤ s.val from less)
      have : o.val + i < below (shardOf 32) (records.map stage) records.length (shardOfRec x + 1) := ends
      omega
    · have := below_mono (shardOf 32) (records.map stage) records.length (show s.val + 1 ≤ shardOfRec x from more)
      omega
  · rintro ⟨mx,mine⟩
    obtain ⟨k,ak⟩ := List.mem_iff_getElem?.mp mx
    have here := h.placed k x ak
    have ends := spot_end (g := shardOf 32) (stage_at ak)
    rw [length] at ends
    have ends : spot (shardOf 32) (records.map stage) k (stage x) < below (shardOf 32) (records.map stage) records.length (shardOfRec x + 1) := ends
    have starts : spot (shardOf 32) (records.map stage) k (stage x) = below (shardOf 32) (records.map stage) records.length (shardOfRec x) +
        before (shardOf 32) (records.map stage) (shardOfRec x) k := by unfold spot; rw [length]; rfl
    rw [mine] at ends starts
    refine List.mem_of_getElem? (i := before (shardOf 32) (records.map stage) s.val k) ?_
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,show o.val + before (shardOf 32) (records.map stage) s.val k =
      spot (shardOf 32) (records.map stage) k (stage x) by omega]
    exact here

/-- Where the fragments of each section start, from these numbers of fragments. -/
def SumsOf (counts : List Std.U32) (starts : List Std.Usize) : Prop := starts.length = counts.length + 1 ∧
  ∀ (i : Nat) (s : Std.Usize), starts[i]? = some s → s.val = ((counts.take i).map (·.val)).sum

/-- Two fragments never share a place. -/
theorem places_apart {counts : List Std.U32} {starts : List Std.Usize} (h : SumsOf counts starts) {i j k l : Nat} {c d : Std.U32} {s t : Std.Usize}
    (ci : counts[i]? = some c) (dj : counts[j]? = some d) (si : starts[i]? = some s) (tj : starts[j]? = some t) (kc : k < c.val) (ld : l < d.val)
    (same : s.val + k = t.val + l) : i = j ∧ k = l := by
  have vs := h.2 i s si
  have vt := h.2 j t tj
  have ordered {i j : Nat} {c : Std.U32} (ci : counts[i]? = some c) (lt : i < j) :
      ((counts.take i).map (·.val)).sum + c.val ≤ ((counts.take j).map (·.val)).sum := by
    have step : ((counts.take (i+1)).map (·.val)).sum = ((counts.take i).map (·.val)).sum + c.val := by
      rw [List.take_add_one,ci]; simp
    rw [← step]
    have : counts.take (i+1) <+: counts.take j := List.take_prefix_take_left (by omega)
    obtain ⟨more,eq⟩ := this
    rw [← eq]; simp
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · have := ordered ci lt
    omega
  · rw [si] at tj
    cases tj
    exact ⟨rfl,by omega⟩
  · have := ordered dj lt
    omega

theorem frag_starts_sound (groups : Slice Group) (inputs : Std.Usize)
    (room : ((groups.val.flatMap (·.counts.val)).map (·.val)).sum ≤ Std.Usize.max)
    (few : (groups.val.flatMap (·.counts.val)).length < Std.Usize.max) (less : inputs.val < Std.Usize.max) :
    Ends (frag_starts groups inputs) fun r => SumsOf (groups.val.flatMap (·.counts.val)) r.val := by
  unfold frag_starts
  obtain ⟨one,run,wraps,_⟩ := Straight.plusSize inputs 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter groups = ok ⟨groups,0⟩ := rfl
  simp only [run,wraps,lift,bind_ok,start]
  -- The counts seen so far have their starts, and `at` is their total.
  let Seen (counts : List Std.U32) (starts : List Std.Usize) (at_ : Nat) : Prop := starts.length = counts.length ∧
    at_ = (counts.map (·.val)).sum ∧ ∀ (i : Nat) (s : Std.Usize), starts[i]? = some s → s.val = ((counts.take i).map (·.val)).sum
  have seen : Ends (frag_starts_loop0 ⟨groups,0⟩ (alloc.vec.Vec.with_capacity Std.Usize one) 0#usize) fun r =>
      Seen (groups.val.flatMap (·.counts.val)) r.1.val r.2.val := by
    unfold frag_starts_loop0
    refine Ends.loops
      (fun x : core.slice.iter.Iter Group × alloc.vec.Vec Std.Usize × Std.Usize => ∃ k, x.1 = ⟨groups,k⟩ ∧ k ≤ groups.val.length ∧
        Seen ((groups.val.take k).flatMap (·.counts.val)) x.2.1.val x.2.2.val) (fun x => groups.val.length - x.1.i) ?_
      ⟨0,rfl,Nat.zero_le _,by simp [Seen,alloc.vec.Vec.with_capacity]⟩
    rintro ⟨it,starts,at_⟩ ⟨k,rfl,within,seen⟩
    dsimp only at seen
    dsimp only [uncurry]
    unfold frag_starts_loop0.body
    refine (element_returns _).step fun x step => ?_
    obtain ⟨keep,stop,go⟩ := next_element x step
    obtain ⟨o,rest⟩ := x
    cases o with
    | none =>
      have := (stop rfl).1
      dsimp only at this
      rw [List.take_of_length_le this] at seen
      refine Ends.ret ?_
      exact seen
    | some g =>
      obtain ⟨here,fwd⟩ := go g rfl
      dsimp only at here fwd keep ⊢
      have lt := (List.getElem?_eq_some_iff.mp here).1
      have grown : (groups.val.take (k+1)).flatMap (·.counts.val) = (groups.val.take k).flatMap (·.counts.val) ++ g.counts.val := by
        rw [List.take_add_one,here]; simp
      have fits : (((groups.val.take k).flatMap (·.counts.val) ++ g.counts.val).map (·.val)).sum ≤ Std.Usize.max := by
        rw [← grown]
        refine Nat.le_trans ?_ room
        obtain ⟨more,eq⟩ := List.take_prefix (k+1) groups.val
        conv => rhs; rw [← eq]
        rw [List.flatMap_append,List.map_append,List.sum_append]
        exact Nat.le_add_right _ _
      have count_ : ((groups.val.take k).flatMap (·.counts.val) ++ g.counts.val).length ≤ (groups.val.flatMap (·.counts.val)).length := by
        rw [← grown]
        obtain ⟨more,eq⟩ := List.take_prefix (k+1) groups.val
        conv => rhs; rw [← eq]
        rw [List.flatMap_append,List.length_append]
        exact Nat.le_add_right _ _
      have deref : (alloc.vec.Vec.deref g.counts).val = g.counts.val := by simp [alloc.vec.Vec.deref]
      refine Ends.step (mid := fun it => it = ⟨alloc.vec.Vec.deref g.counts,0⟩) ⟨_,rfl,rfl⟩ fun it eq => ?_
      subst eq
      refine Ends.step (mid := fun r => Seen ((groups.val.take k).flatMap (·.counts.val) ++ g.counts.val) r.1.val r.2.val) ?_
        fun r inner => Ends.ret ⟨⟨k+1,by cases rest; simp_all,lt,by dsimp only; rw [grown]; exact inner⟩,by dsimp only; omega⟩
      unfold frag_starts_loop0_loop0
      refine Ends.loops
        (fun x : core.slice.iter.Iter Std.U32 × alloc.vec.Vec Std.Usize × Std.Usize => ∃ j, x.1 = ⟨alloc.vec.Vec.deref g.counts,j⟩ ∧
          j ≤ g.counts.val.length ∧ Seen ((groups.val.take k).flatMap (·.counts.val) ++ g.counts.val.take j) x.2.1.val x.2.2.val) (fun x => g.counts.val.length - x.1.i) ?_
        ⟨0,rfl,Nat.zero_le _,by simpa using seen⟩
      rintro ⟨it,starts,at_⟩ ⟨j,rfl,within,size,total,each⟩
      dsimp only at size total each
      dsimp only [uncurry]
      unfold frag_starts_loop0_loop0.body
      refine (element_returns _).step fun x step => ?_
      obtain ⟨keep,stop,go⟩ := next_element x step
      obtain ⟨o,rest⟩ := x
      cases o with
      | none =>
        have := (stop rfl).1
        dsimp only at this
        rw [deref] at this
        rw [List.take_of_length_le this] at size total each
        refine Ends.ret ?_
        exact ⟨size,total,each⟩
      | some c =>
        obtain ⟨here,fwd⟩ := go c rfl
        dsimp only at here fwd keep ⊢
        rw [deref] at here
        have lt := (List.getElem?_eq_some_iff.mp here).1
        have grown : (groups.val.take k).flatMap (·.counts.val) ++ g.counts.val.take (j+1) =
            ((groups.val.take k).flatMap (·.counts.val) ++ g.counts.val.take j) ++ [c] := by
          rw [List.take_add_one,here]; simp
        have upto : ((((groups.val.take k).flatMap (·.counts.val) ++ g.counts.val.take j) ++ [c]).map (·.val)).sum ≤ Std.Usize.max := by
          refine Nat.le_trans ?_ fits
          rw [← grown]
          obtain ⟨more,eq⟩ := List.take_prefix (j+1) g.counts.val
          conv => rhs; rw [← eq]
          simp only [List.map_append,List.sum_append]
          omega
        rw [List.map_append,List.sum_append,← total] at upto
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at upto
        have sofar : starts.val.length < Std.Usize.max := by
          rw [List.length_append] at size count_
          rw [size,List.length_take]
          omega
        refine (push_returns sofar).step fun starts1 more => ?_
        have more := pushed starts1 more
        obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize at_ (UScalar.cast .Usize c) (by rw [small_size]; exact upto)
        rw [small_size] at sum
        simp only [run,wraps,lift,bind_ok]
        refine Ends.ret ⟨⟨j+1,by cases rest; simp_all,lt,?_⟩,by dsimp only; omega⟩
        dsimp only
        rw [grown]
        generalize (groups.val.take k).flatMap (·.counts.val) ++ g.counts.val.take j = sofar at size total each ⊢
        refine ⟨by rw [more,List.length_append,List.length_append,size]; simp,by rw [sum,total]; simp,fun i s at_i => ?_⟩
        rw [more] at at_i
        by_cases old : i < starts.val.length
        · rw [List.getElem?_append_left old] at at_i
          rw [each i s at_i,List.take_append_of_le_length (by omega)]
        · have : i = starts.val.length := by have := (List.getElem?_eq_some_iff.mp at_i).1; simp at this; omega
          subst this
          rw [List.getElem?_concat_length] at at_i
          cases at_i
          rw [size,List.take_left']
          · exact total
          · rfl
  refine Ends.step seen fun r ⟨size,total,each⟩ => ?_
  obtain ⟨starts,at_⟩ := r
  dsimp only at size total each ⊢
  refine (push_returns (by rw [size]; exact few)).ends fun out more => ?_
  have more := pushed out more
  refine ⟨by rw [more,List.length_append,size]; rfl,fun i s at_i => ?_⟩
  rw [more] at at_i
  by_cases old : i < starts.val.length
  · rw [List.getElem?_append_left old] at at_i
    exact each i s at_i
  · have : i = starts.val.length := by have := (List.getElem?_eq_some_iff.mp at_i).1; simp at this; omega
    subst this
    rw [List.getElem?_concat_length] at at_i
    cases at_i
    rw [size,List.take_of_length_le (le_refl _)]
    exact total

#print axioms place_records_sound
#print axioms shard_run
#print axioms places_apart
#print axioms frag_starts_sound
end bald_layout_bin_merge_dedup
