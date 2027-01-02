import FinishRows
import TailPlaces

/-! The steps of `finish_merge_dedup` return. The theorems named `_gives` say with what. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range at_slice slice_mut small_size range_returns read_slice element_returns got_returns push_returns Returns Returns.step Returns.of)
open bald_layout_merge_types (OutputSectionId OutputSection MergeFrag)
open bald_layout_bin_merge_core (MergeInputId)
open bald_layout_bin_merge_finish.bald_layout_bin_merge_names (MergeNameId)
open bald_layout_placement (Placement PlacementTarget)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem set_returns {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (lt : i.val < v.val.length) : Ends (Slice.update v i x) fun w => w.val = v.val.set i.val x := by
  obtain ⟨w,run,h⟩ := Straight.result (Slice.update_spec v i x (by simpa using lt))
  exact ⟨w,run,by rw [h]; simp⟩

private theorem got_mut {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} (lt : i.val < v.val.length) :
    Ends (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i) fun r => ∀ x, (r.2 x).val.length = v.val.length := by
  simp only [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨r,run,_,h⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i (by simpa using lt))
  exact ⟨r,run,fun x => by rw [h]; simp⟩

theorem input_sections_returns (files : Slice (bald_input_types.ObjectFile (σ := σ))) (inputs : Slice bald_input_types.InputSectionId) (name_of : Slice MergeNameId)
    (osec_of : Slice OutputSectionId) (sizes : Slice (Option (Std.U64 × Std.U64))) (each : inputs.val.length ≤ name_of.val.length)
    (known : ∀ n ∈ name_of.val, n.val < osec_of.val.length) (room : sizes.val.length = osec_of.val.length) (entry : ∀ s ∈ inputs.val, Returns (entry_size files s)) :
    Ends (input_sections files inputs name_of osec_of sizes) fun r => r.2.val.length = osec_of.val.length := by
  have len : (Slice.len inputs).val = inputs.val.length := by simp
  unfold input_sections input_sections_loop
  dsimp only
  refine Ends.step (mid := fun w => w.val = name_of.val.take inputs.val.length) ?_ fun names cut => ?_
  · have run : Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice MergeNameId) name_of { «end» := Slice.len inputs }) := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
      split
      · exact ⟨_,rfl⟩
      · rename_i no
        exact absurd (by simpa using each) no
    exact run.ends fun w ran => by have := _root_.bald_layout_bin_merge_dedup.to_words w ran; rw [this,len]
  refine Ends.step (mid := fun _ => True) ?_ fun zero _ => ?_
  · unfold OutputSectionId.from_usize_unchecked
    first
      | exact ⟨_,rfl,trivial⟩
      | have le : (0#usize : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by rw [UScalar.le_equiv,small_size]; decide
        simp only [lift,bind_ok,massert,le,ite_true]
        exact ⟨_,rfl,trivial⟩
  obtain ⟨v,run,_,size⟩ := Straight.result (alloc.vec.from_elem_global_spec OutputSectionId.Insts.CoreCloneClone zero (Slice.len inputs) rfl)
  refine Ends.step (mid := fun w => w.val.length = inputs.val.length) ⟨v,run,by rw [← len]; exact size⟩ fun made count => ?_
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Slice (Option (Std.U64 × Std.U64)) × alloc.vec.Vec OutputSectionId =>
      x.1.end.val = inputs.val.length ∧ x.2.1.val.length = osec_of.val.length ∧ x.2.2.val.length = inputs.val.length) (fun x => inputs.val.length - x.1.start.val) ?_ ⟨len,room,count⟩
  rintro ⟨range,sizes,made⟩ ⟨stop,room,count⟩
  dsimp only at stop room count
  unfold input_sections_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none => exact Ends.ret room
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine (read_slice (by rw [cut,List.length_take]; omega)).step fun n n_ => ?_
    have n_ := at_slice n n_
    rw [cut,List.getElem?_take_of_lt (by omega)] at n_
    have low := known n (List.mem_of_getElem? n_)
    simp only [MergeNameId.index,lift,bind_ok]
    refine (read_slice (by omega)).step fun input input_ => ?_
    refine (entry input (List.mem_of_getElem? (at_slice input input_))).step fun size _ => ?_
    refine (read_slice (by rw [small_size,room]; exact low)).step fun old _ => ?_
    refine Ends.step (mid := fun p => p.1 = range1) ?_ fun p stays => ?_
    · cases old with
      | none => exact Ends.ret rfl
      | some old =>
        dsimp only
        have pick : ∃ b, core.tuple.PartialEqPair.ne core.cmp.PartialEqU64 core.cmp.PartialEqU64 old size = ok b := by
          simp [core.tuple.PartialEqPair.ne,core.cmp.PartialEqU64]
          by_cases h : old.1.val = size.1.val <;> by_cases g : old.2.val = size.2.val <;> simp [h,g]
        obtain ⟨b,run⟩ := pick
        rw [run,bind_ok]
        cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true,bind_ok] <;> exact Ends.ret rfl
    obtain ⟨range2,p⟩ := p
    dsimp only at stays
    subst stays
    refine Ends.step (set_returns (by rw [small_size,room]; exact low)) fun s s_ => ?_
    refine (read_slice (by rw [small_size]; exact low)).step fun osi _ => ?_
    refine Ends.step (got_mut (by omega)) fun w w_ => ?_
    exact Ends.ret ⟨⟨by dsimp only; rw [same]; exact stop,by dsimp only; rw [s_,List.length_set]; exact room,by dsimp only; rw [w_]; exact count⟩,by dsimp only; omega⟩

theorem store_entry_sizes_returns (osec_of : Slice OutputSectionId) (sizes : Slice (Option (Std.U64 × Std.U64))) (sections : Slice OutputSection)
    (room : osec_of.val.length ≤ sizes.val.length) (inside : ∀ o ∈ osec_of.val, o.val < sections.val.length) :
    Returns (store_entry_sizes osec_of sizes sections) := by
  refine Returns.of (p := fun _ => True) ?_
  unfold store_entry_sizes store_entry_sizes_loop
  have len : (Slice.len osec_of).val = osec_of.val.length := by simp
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Slice OutputSection => x.1.end.val = osec_of.val.length ∧ x.2.val.length = sections.val.length)
    (fun x => osec_of.val.length - x.1.start.val) ?_ ⟨len,rfl⟩
  rintro ⟨range,now⟩ ⟨stop,count⟩
  dsimp only at stop count
  unfold store_entry_sizes_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none => exact Ends.ret trivial
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine (read_slice (by omega)).step fun known _ => ?_
    cases known with
    | none => exact Ends.ret ⟨⟨by dsimp only; rw [same]; exact stop,count⟩,by dsimp only; omega⟩
    | some p =>
      obtain ⟨size,flags⟩ := p
      refine (read_slice (by omega)).step fun o o_ => ?_
      have low := inside o (List.mem_of_getElem? (at_slice o o_))
      simp only [OutputSectionId.index,lift,bind_ok]
      refine (index_mut_returns (by rw [small_size,count]; exact low)).step fun w w_ => ?_
      obtain ⟨_,put⟩ := slice_mut w w_
      obtain ⟨s,back⟩ := w
      dsimp only at put
      dsimp only [uncurry]
      have pick : ∃ z, (if s.size = 0#u64 then ok size else ok 0#u64 : Result Std.U64) = ok z := by split <;> exact ⟨_,rfl⟩
      obtain ⟨z,run⟩ := pick
      simp only [run,merge_flag,strings_flag,bind_ok]
      split <;>
      · refine Ends.ret ⟨⟨by dsimp only; rw [same]; exact stop,?_⟩,by dsimp only; omega⟩
        dsimp only
        rw [put,List.length_set]; exact count

private theorem place_names_refuses {shards : Std.Usize} (all : Slice bald_layout_bin_merge_dedup.ShardDedup) (names : Slice (Option MergeNameId))
    (sections : Slice OutputSection) (bases : Slice (Array Std.U64 shards)) (behind : alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64)) (le : names.val.length ≤ sections.val.length) :
    Gives (place_names all names sections bases behind) fun r => r.2.1.val.length = sections.val.length ∧ ∀ x, r.1 = some x → x.val < sections.val.length := by
  unfold place_names place_names_loop
  have len : (Slice.len names).val = names.val.length := by simp
  refine Gives.loops (fun x : core.ops.range.Range Std.Usize × Slice OutputSection × Slice (Array Std.U64 shards) × alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64) =>
      x.1.end.val = names.val.length ∧ x.2.1.val.length = sections.val.length) ?_ ⟨len,rfl⟩
  rintro ⟨range,secs,bs,beh⟩ ⟨stop,count⟩
  dsimp only at stop count
  unfold place_names_loop.body
  dsimp only [uncurry]
  refine .step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none => exact .ret ⟨count,fun _ no => by cases no⟩
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine .step fun entry _ => ?_
    cases entry with
    | none => exact .ret ⟨by rw [same]; exact stop,count⟩
    | some id =>
      refine .step fun s _ => ?_
      simp only [MergeNameId.index,bind_ok]
      refine .step fun regions _ => .step fun p _ => ?_
      cases p with
      | none => exact .ret ⟨count,fun x is => by cases is; omega⟩
      | some p =>
        obtain ⟨b,size_,others⟩ := p
        dsimp only
        refine .step fun r1 _ => .step fun r2 r2_ => ?_
        obtain ⟨_,put2⟩ := slice_mut r2 r2_
        obtain ⟨_,back1⟩ := r1
        obtain ⟨s2,back2⟩ := r2
        dsimp only at put2 ⊢
        have kept : (back2 {s2 with size := size_}).val.length = sections.val.length := by rw [put2,List.length_set]; exact count
        split
        · exact .step fun _ _ => .step fun _ _ => .step fun _ _ => .ret ⟨by rw [same]; exact stop,kept⟩
        · exact .ret ⟨by rw [same]; exact stop,kept⟩

/-- The section that `place_shards` refuses is one of the sections. -/
theorem place_shards_refuses {shards : Std.Usize} (all : Slice bald_layout_bin_merge_dedup.ShardDedup) (osec : Slice OutputSectionId) (sections : Slice OutputSection)
    (behind : alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64)) (small : sections.val.length < 2^32) (short : osec.val.length < 2^32) (inside : ∀ o ∈ osec.val, o.val < sections.val.length)
    (apart : ∀ (i j : Nat) (a b : OutputSectionId), osec.val[i]? = some a → osec.val[j]? = some b → a.val = b.val → i = j) :
    Gives (place_shards shards all osec sections behind) fun r => ∀ x, r.1 = .Err x → x.val < r.2.1.val.length := by
  unfold place_shards
  refine .step fun names made => ?_
  obtain ⟨names',run,count,_⟩ := names_ends osec (Slice.len sections) short (by simpa using inside) apart
  rw [run] at made
  obtain rfl := returned made
  have count : names'.val.length = sections.val.length := by simpa using count
  refine .step fun _ _ => .step fun _ _ => .step fun w ran => ?_
  have done_ : w.2.1.val.length = sections.val.length ∧ ∀ x, w.1 = some x → x.val < sections.val.length := by
    refine place_names_refuses _ _ _ _ _ ?_ w ran
    rw [bare]; exact Nat.le_of_eq count
  obtain ⟨o,sections1,bases,behind⟩ := w
  dsimp only [uncurry] at done_ ⊢
  cases o with
  | some x => exact .ret fun y is => by cases is; dsimp only; rw [done_.1]; exact done_.2 _ rfl
  | none => exact .ret fun _ no => by cases no

theorem finish_tables_returns {shards offsets : Std.Usize} (par : bald_par.Par) (storage : bald_input_storage.LinkStorage) (tables : alloc.vec.Vec (Slice MergeFrag))
    (sections : Slice MergeInputId) (late : DeferredTables offsets) (places : ShardPlaces shards)
    (named : sections.val.length = tables.val.length) (covered : tables.val.length ≤ late.deferred.val.length) : Returns (finish_tables par storage tables sections late places) := by
  refine Returns.of (p := fun _ => True) ?_
  unfold finish_tables
  simp only [one_late,bind_ok]
  split
  · unfold deferred_tables
    simp only [massert,named,go_ends covered,ite_true,bind_ok]
    exact (vec_ends (by rw [List.length_zipWith]; have := tables.property; omega)).step fun _ _ => Ends.ret trivial
  simp only [alloc.vec.IntoIteratorVec.into_iter_borrowed,bind_ok]
  unfold finish_tables_loop
  refine Ends.step (mid := fun _ => True) ?_ fun r _ => Ends.ret trivial
  have few := tables.property
  refine Ends.loops (fun x : alloc.vec.into_iter.IntoIter (Slice MergeFrag) × (alloc.vec.into_iter.IntoIter (Slice MergeFrag) → alloc.vec.into_iter.IntoIter (Slice MergeFrag)) ×
      alloc.vec.Vec FinishedTable => x.2.2.val.length + x.1.val.length = tables.val.length) (fun x => x.1.val.length) ?_ (by simp [alloc.vec.Vec.new])
  rintro ⟨it,back,made⟩ so_far
  dsimp only at so_far
  unfold finish_tables_loop.body
  dsimp only [uncurry]
  unfold alloc.vec.into_iter.IteratorIntoIter.next_borrowed alloc.vec.into_iter.IteratorIntoIter.next
  split
  · simp only [bind_ok,uncurry]
    exact Ends.ret trivial
  · rename_i rows rest some_
    simp only [bind_ok,uncurry]
    have more := congrArg List.length some_
    simp only [List.length_cons] at more
    refine (push_returns (by omega)).step fun made' push => Ends.ret ?_
    have push := congrArg List.length (pushed made' push)
    simp only [List.length_append,List.length_cons,List.length_nil] at push
    dsimp only
    constructor <;> simp <;> omega

/-- Input `i` is where the caller put it, and its representative is in the same section. Its table has rows, or is left for later. -/
structure Owns {shards offsets : Std.Usize} (c : finish_merge_dedup.closure shards offsets) (i : Nat) : Prop where
  own : ∃ rep k o, c.1.val[i]? = some rep ∧ MergeInputId.index rep = ok k ∧ c.2.1.val[i]? = some o ∧ c.2.1.val[k.val]? = some o
  table : ∃ t table, c.2.2.2.1.val[i]? = some t ∧ c.2.2.1.val[t.val]? = some table ∧ ∀ rows, table = .Eager rows → rows.val ≠ []

private theorem read_vec {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  obtain ⟨y,run⟩ := got_returns (List.getElem?_eq_some_iff.mp h).1
  have := got y run
  rw [h] at this
  rw [run,Option.some.inj this]

private theorem take {α β : Type} {m : Result α} {x : α} {f : α → Result β} {post : β → Prop} (is : m = ok x) (rest : Ends (f x) post) : Ends (m >>= f) post := by
  rw [is]; simpa using rest

theorem closure_returns {shards offsets : Std.Usize} (c : finish_merge_dedup.closure shards offsets) (i : Std.Usize) (owns : Owns c i.val) :
    ∃ m, finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap.call_mut shards offsets c i = ok (m,c) := by
  suffices all : Ends (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap.call_mut shards offsets c i) fun r => r.2 = c by
    obtain ⟨⟨m,_⟩,run,rfl⟩ := all
    exact ⟨m,run⟩
  obtain ⟨⟨rep,k,o,h1,h2,h3,h4⟩,t,table,h5,h6,h7⟩ := owns
  obtain ⟨reps,sections,tables,of_,storage,radix⟩ := c
  dsimp only at h1 h3 h4 h5 h6
  have h6 : tables.val[(UScalar.cast .Usize t : Std.Usize).val]? = some table := by rw [small_size t]; exact h6
  have full {rows} (is : table = .Eager rows) {own : Bool} : (do massert (rows.val ≠ []); ok (o,some rows,own) : Result bald_layout_merge_types.FragMap) = ok (o,some rows,own) := by simp [massert,h7 rows is]
  unfold finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap.call_mut
  -- The checked translation reads the sections first, for its assertion.
  first
    | refine take (read_vec h1) (take (read_vec h3) (take h2 (take (read_vec h4) (take (x := true) ?_ (take (x := ()) ?_ (take (read_vec h5) (take (x := UScalar.cast .Usize t) rfl
        (take (read_vec h6) ?_))))))))
      · simp [OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq]
      · simp [massert]
      · cases table with
        | Eager rows => dsimp only; split <;> exact take (full rfl) (Ends.ret rfl)
        | Lazy _ => exact take rfl (Ends.ret rfl)
    | refine take (read_vec h1) (take h2 (take (read_vec h5) (take (x := UScalar.cast .Usize t) rfl (take (read_vec h6) ?_))))
      cases table with
      | Eager rows => dsimp only; split <;> exact take (read_vec h3) (take (full rfl) (Ends.ret rfl))
      | Lazy _ => exact take (read_vec h3) (take rfl (Ends.ret rfl))

/-- Each input names its place in the list, which the checked build asserts. -/
def Listed (inputs : List bald_input_types.InputSectionId) (placements : List (Slice Placement)) : Prop :=
  ∀ (i : Nat) (s : bald_input_types.InputSectionId), inputs[i]? = some s → i < 2^32 ∧ ∃ file p, placements[s.file.val]? = some file ∧ file.val[s.section.val]? = some p ∧
    p.out_sec.val = 2 ∧ p.offset.val = i

/-- The merged inputs are in no output section, so tails do not move them. -/
theorem Listed.moved {inputs : List bald_input_types.InputSectionId} {P : Nat → Prop} {old new : List (Slice Placement)} (h : Listed inputs old) (m : Moves P old new) : Listed inputs new := by
  intro i s at_
  obtain ⟨few,file,p,h1,h2,h3,h4⟩ := h i s at_
  obtain ⟨file',g1,g2⟩ := m.2 _ _ h1
  obtain ⟨q,g3,g4,g5⟩ := g2.2 _ _ h2
  obtain rfl := g5 fun x ⟨no,_⟩ => absurd no (by omega)
  exact ⟨few,file',q,g1,g3,h3,h4⟩

private theorem map_id (p : Placement) (i : Nat) (few : i < 2^32) (two : p.out_sec.val = 2) (is : p.offset.val = i) :
    ∃ m, Placement.checked_merge_map p = ok (some m) ∧ m.val = i := by
  have merge : p.out_sec = PlacementTarget.MERGE := by
    refine (UScalar.eq_equiv ..).mpr ?_
    rw [two]; unfold PlacementTarget.MERGE; rfl
  have top : (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2^32 - 1 := by decide
  have le : p.offset ≤ (UScalar.cast .U64 core.num.U32.MAX : Std.U64) := by rw [UScalar.le_equiv,top]; omega
  have wide : (UScalar.cast .Usize p.offset : Std.Usize).val = i := by
    rw [UScalar.cast_val_eq,is]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le few (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))
  have le' : (UScalar.cast .Usize p.offset : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
    rw [UScalar.le_equiv,wide,small_size]; show i ≤ 2^32 - 1; omega
  refine ⟨UScalar.cast .U32 (UScalar.cast .Usize p.offset : Std.Usize),?_,?_⟩
  · unfold Placement.checked_merge_map Placement.merge_map bald_layout_merge_types.MergeMapId.from_usize_unchecked
    simp only [merge,lift,bind_ok,le,le',ite_true,massert]
  · rw [UScalar.cast_val_eq,wide]; exact Nat.mod_eq_of_lt few

open core.iter.traits.iterator in
theorem from_assigned_returns {shards offsets : Std.Usize} (c : finish_merge_dedup.closure shards offsets) (inputs : alloc.vec.Vec bald_input_types.InputSectionId)
    (placements : Slice (Slice Placement)) (listed : Listed inputs.val placements.val) (owns : ∀ i < inputs.val.length, Owns c i) :
    Returns (bald_layout_placement.merge.MergeRows.from_assigned (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap shards offsets) inputs placements c) := by
  obtain ⟨xs,yields,values⟩ := Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len inputs)
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  have len : (alloc.vec.Vec.len inputs).val = inputs.val.length := by simp
  have call (x : Std.Usize) (mx : x ∈ xs) : ∃ m, finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap.call_mut shards offsets c x = ok (m,c) := by
    refine closure_returns c x (owns x.val ?_)
    have : x.val ∈ List.range' (0#usize : Std.Usize).val ((alloc.vec.Vec.len inputs).val - (0#usize : Std.Usize).val) := by rw [← values]; exact List.mem_map_of_mem mx
    rw [List.mem_range'_1] at this
    omega
  classical
  let g (x : Std.Usize) : bald_layout_merge_types.FragMap := if h : x ∈ xs then (call x h).choose else (0#u32,none,false)
  obtain ⟨maps,made,_⟩ := (yields.map (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap shards offsets) c g fun x mx => by
    simp only [g,dite_eq_left mx]
    exact (call x mx).choose_spec).collect (by
      rw [List.length_map]
      have := congrArg List.length values
      simp only [List.length_map,List.length_range'] at this
      have := inputs.property
      omega)
  unfold bald_layout_placement.merge.MergeRows.from_assigned
  -- The checked translation asserts first that the placements name these inputs.
  first
    | simp only [core.iter.traits.iterator.Iterator.map.default,bind_ok,made]
      exact ⟨_,rfl⟩
    | let test := bald_layout_placement.merge.MergeRows.from_assigned.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1InputSectionIdBool
          (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap shards offsets)
      have ends : Ends (Iterator.find.default (IteratorEnumerate (IteratorSliceIter bald_input_types.InputSectionId)) test.negate
          ⟨⟨alloc.vec.Vec.deref inputs,0⟩,0#usize⟩ placements) fun result => result.1 = none := by
          unfold Iterator.find.default
          refine Ends.loops (fun e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter bald_input_types.InputSectionId) × Slice (Slice Placement) =>
            e.1.iter.slice = alloc.vec.Vec.deref inputs ∧ e.1.count.val = e.1.iter.i ∧ e.2 = placements)
            (fun e => inputs.val.length - e.1.iter.i) ?_ ⟨rfl,rfl,rfl⟩
          rintro ⟨⟨it,count⟩,places⟩ ⟨is,at_,rows⟩
          dsimp only at is at_ rows
          subst places
          simp only [uncurry,IteratorEnumerate,core.iter.adapters.enumerate.IteratorEnumerate.next]
          obtain ⟨⟨o,it1⟩,run⟩ := element_returns it
          have run' : (core.iter.traits.iterator.IteratorSliceIter bald_input_types.InputSectionId).next it = ok (o,it1) := run
          obtain ⟨keeps,_,go⟩ := next_element _ run
          dsimp only at keeps go
          simp only [run,run',bind_ok,uncurry]
          cases o with
          | none =>
            simp only [bind_ok]
            exact Ends.ret rfl
          | some s =>
            obtain ⟨here,next_⟩ := go s rfl
            rw [is,bare] at here
            obtain ⟨few,file,p,h1,h2,h3,h4⟩ := listed _ s here
            obtain ⟨z,plus,wraps,sum⟩ := Straight.plusSize count 1#usize (by
              have : (1#usize : Std.Usize).val = 1 := rfl
              have : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
              have := (List.getElem?_eq_some_iff.mp here).1
              have := inputs.property
              omega)
            obtain ⟨m,named,value⟩ := map_id p _ few h3 h4
            have get1 : Slice.index_usize placements (UScalar.cast .Usize s.file) = ok file := by simp [Slice.index_usize,small_size,h1]
            have get2 : Slice.index_usize file (UScalar.cast .Usize s.section) = ok p := by simp [Slice.index_usize,small_size,h2]
            have same : (UScalar.cast .Usize m : Std.Usize) = count := UScalar.eq_of_val_eq (by rw [small_size,value,at_])
            simp only [plus,bind_ok,bind_tc_ok,uncurry,test,core.ops.function.FnMut.negate,
              bald_layout_placement.merge.MergeRows.from_assigned.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1InputSectionIdBool,
              bald_layout_placement.merge.MergeRows.from_assigned.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1InputSectionIdBool.call_mut,
              bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,
              bald_input_types.SectionId.index,get1,bald_layout_placement.Placements.at,get2,named,
              core.option.Option.is_some_and,bald_layout_placement.merge.MergeRows.from_assigned.closure.closure.Insts.CoreOpsFunctionFnOnceTupleMergeMapIdBool.call_once,bald_layout_merge_types.MergeMapId.index,
              same,decide_true,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
            have lt := (List.getElem?_eq_some_iff.mp here).1
            exact Ends.ret ⟨⟨keeps.trans is,by dsimp only; rw [sum,next_,at_]; rfl,rfl⟩,by dsimp only; omega⟩
      obtain ⟨⟨bad,rest⟩,checked,ok_⟩ := ends
      change bad = none at ok_
      subst bad
      dsimp only [test] at checked
      simp only [core.slice.Slice.iter,Iterator.enumerate.trait_default,Iterator.enumerate.default,Iterator.map.default,
        Iterator.all.default,bind_ok,checked,uncurry,Option.isNone,massert,ite_true,made]
      exact ⟨_,rfl⟩

#print axioms input_sections_returns
#print axioms store_entry_sizes_returns
#print axioms place_shards_refuses
#print axioms finish_tables_returns
#print axioms from_assigned_returns
end bald_layout_bin_merge_finish
