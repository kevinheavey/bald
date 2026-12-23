import RaggedTable
import Straight

/-! A set of table positions gives them in row and column order. Few positions are sorted and many are found again by
scanning the marks. Both give the same list. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator
namespace bald_ragged_table
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Position := Std.Usize × Std.Usize

def place (p : Position) : Nat × Nat := (p.1.val,p.2.val)

/-- The entries of a row. -/
def cells {T : Type} (t : RaggedTable T) (row : Nat) : List T :=
  (t.entries.val.take (t.starts.val[row + 1]?.elim 0 (·.val))).drop (t.starts.val[row]?.elim 0 (·.val))

/-- The marked columns of a row that starts at column `c`. -/
def columns (row : Nat) : Nat → List Bool → List (Nat × Nat)
  | _, [] => []
  | c, m :: ms => if m then (row,c) :: columns row (c + 1) ms else columns row (c + 1) ms

/-- Every marked position, by row and then by column. -/
def marked (t : RaggedTable Bool) : List (Nat × Nat) :=
  (List.range' 0 (t.starts.val.length - 1)).flatMap fun row => columns row 0 (cells t row)

/-- The offsets of the rows never decrease and stay inside the entries. -/
structure Shaped {T : Type} (t : RaggedTable T) : Prop where
  ordered : t.starts.val.Pairwise fun a b => a.val ≤ b.val
  inside : ∀ s ∈ t.starts.val, s.val ≤ t.entries.val.length

/-- The order of positions. -/
def before (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private theorem columns_from {row c : Nat} {ms : List Bool} {p : Nat × Nat} (h : p ∈ columns row c ms) : p.1 = row ∧ c ≤ p.2 := by
  induction ms generalizing c with
  | nil => simp [columns] at h
  | cons m ms ih =>
    unfold columns at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := ih h; omega
    · have := ih h; omega

private theorem columns_ordered (row c : Nat) (ms : List Bool) : (columns row c ms).Pairwise before := by
  induction ms generalizing c with
  | nil => simp [columns]
  | cons m ms ih =>
    unfold columns
    split
    · refine List.pairwise_cons.mpr ⟨fun p h => ?_,ih _⟩
      have := columns_from h
      exact .inr ⟨this.1.symm,by simp; omega⟩
    · exact ih _

theorem marked_ordered (t : RaggedTable Bool) : (marked t).Pairwise before := by
  suffices all : ∀ n first, ((List.range' first n).flatMap fun row => columns row 0 (cells t row)).Pairwise before from all _ _
  intro n first
  induction n generalizing first with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨columns_ordered _ _ _,ih _,fun a ha b hb => ?_⟩
    obtain ⟨row,at_,hb⟩ := List.mem_flatMap.mp hb
    have := columns_from ha
    have := columns_from hb
    have := List.mem_range'_1.mp at_
    exact .inl (by omega)

/-! ### Iterators -/

private theorem ofSlice {T : Type} (s : Slice T) (k : Nat) : (IteratorSliceIter T).Yields ⟨s,k⟩ (s.val.drop k) := by
  by_cases h : k < s.val.length
  · rw [List.drop_eq_getElem_cons h]
    refine .cons (t := ⟨s,k + 1⟩) ?_ (ofSlice s (k + 1))
    simp [core.slice.iter.IteratorSliceIter.next,h]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (t := ⟨s,k⟩) (by simp [core.slice.iter.IteratorSliceIter.next,h])
termination_by s.val.length - k

private theorem counted {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (run : it.Yields i xs) (n : Std.Usize)
    (few : n.val + xs.length ≤ Std.Usize.max) :
    ∃ ps, (IteratorEnumerate it).Yields ⟨i,n⟩ ps ∧ ps.map (fun p => (p.1.val,p.2)) = (List.range' n.val xs.length).zip xs := by
  induction run generalizing n with
  | @nil i j stop =>
    refine ⟨[],.nil (t := ⟨j,n⟩) ?_,by simp⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop]
  | @cons i j x xs step _ ih =>
    simp only [List.length_cons] at few
    obtain ⟨m,add,-,next⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
    have next : m.val = n.val + 1 := next
    obtain ⟨ps,more,all_⟩ := ih m (by omega)
    refine ⟨(n,x) :: ps,.cons (t := ⟨j,m⟩) ?_ more,by simp [all_,next,List.range'_succ]⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]

/-- One row of the scan appends its marked columns. -/
private theorem scan_row (row : Std.Usize) (ms : Slice Bool) (v : alloc.vec.Vec Position)
    (room : v.val.length + (columns row.val 0 ms.val).length ≤ Std.Usize.max) :
    ∃ v', alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket
        (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter Bool))
        RaggedSet.into_sorted_positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0BoolOptionPairUsizeUsize))
        v ⟨⟨⟨ms,0⟩,0#usize⟩,row⟩ = ok v' ∧
      v'.val.map place = v.val.map place ++ columns row.val 0 ms.val := by
  obtain ⟨ps,run,are⟩ := counted (ofSlice ms 0) 0#usize (by simp)
  have kept := run.filterMap
    RaggedSet.into_sorted_positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0BoolOptionPairUsizeUsize row
    (fun p => if p.2 then some (row,p.1) else none) (fun p _ => by
      obtain ⟨c,m⟩ := p
      simp [RaggedSet.into_sorted_positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0BoolOptionPairUsizeUsize.call_mut])
  have cols : (ps.filterMap fun p => if p.2 then some (row,p.1) else none).map place = columns row.val 0 ms.val := by
    simp only [List.drop_zero] at are
    change _ = columns row.val (0#usize).val ms.val
    generalize (0#usize).val = c at are ⊢
    generalize ms.val = l at are ⊢
    clear run kept room
    induction ps generalizing c l with
    | nil =>
      cases l with
      | nil => rfl
      | cons => simp [List.range'_succ] at are
    | cons p ps ih =>
      cases l with
      | nil => simp at are
      | cons m l =>
        simp only [List.map_cons,List.length_cons,List.range'_succ,List.zip_cons_cons,List.cons.injEq,Prod.mk.injEq] at are
        obtain ⟨⟨rfl,rfl⟩,are⟩ := are
        unfold columns
        rw [← ih _ _ are]
        cases h : p.2 <;> simp [h,place]
  have room : (v.val ++ ps.filterMap fun p => if p.2 then some (row,p.1) else none).length ≤ Std.Usize.max := by
    have := congrArg List.length cols
    rw [List.length_map] at this
    rw [List.length_append,this]; exact room
  refine ⟨_,alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket
        (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter Bool))
        RaggedSet.into_sorted_positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0BoolOptionPairUsizeUsize))
        v _ rfl kept room,?_⟩
  rw [alloc.vec.Vec.from_val,List.map_append,cols]

/-- The scan over the rows that remain. -/
private theorem scan (ps : List (Std.Usize × Slice Bool)) (i : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.map.Map
      (core.ops.range.Range Std.Usize) (RaggedTable.iter.closure Bool))) (v : alloc.vec.Vec Position)
    (run : (IteratorEnumerate (IteratorMap (IteratorRange core.iter.range.StepUsize)
      (RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice Bool))).Yields i ps)
    (room : v.val.length + (ps.flatMap fun p => columns p.1.val 0 p.2.val).length ≤ Std.Usize.max) :
    ∃ v', RaggedSet.into_sorted_positions_loop i v = ok v' ∧
      v'.val.map place = v.val.map place ++ ps.flatMap fun p => columns p.1.val 0 p.2.val := by
  induction ps generalizing i v with
  | nil =>
    cases run with | @nil _ after stop =>
    refine ⟨v,?_,by simp⟩
    unfold RaggedSet.into_sorted_positions_loop
    rw [loop.eq_def]
    simp only [RaggedSet.into_sorted_positions_loop.body]
    rw [show core.iter.adapters.enumerate.IteratorEnumerate.next _ i = _ from stop]
    simp
  | cons p ps ih =>
    obtain ⟨r,ms⟩ := p
    cases run with | @cons _ after _ _ step rest =>
    rw [List.flatMap_cons,List.length_append] at room
    dsimp only at room
    obtain ⟨w,row,is⟩ := scan_row r ms v (by omega)
    have len := congrArg List.length is
    simp only [List.length_map,List.length_append] at len
    obtain ⟨v',more,all_⟩ := ih after w rest (by omega)
    refine ⟨v',?_,by rw [all_,is,List.flatMap_cons,List.append_assoc]⟩
    have once : RaggedSet.into_sorted_positions_loop.body i v = ok (cont (after,w)) := by
      unfold RaggedSet.into_sorted_positions_loop.body
      refine (Straight.pass step _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      exact Straight.pass row _
    rw [← more]
    unfold RaggedSet.into_sorted_positions_loop
    rw [loop.eq_def]
    simp only [once,bind_ok,bind_tc_ok]

private theorem row_is {T : Type} (t : RaggedTable T) (shaped : Shaped t) (row : Std.Usize)
    (h : row.val + 1 < t.starts.val.length) : ∃ s, RaggedTable.row t row = ok s ∧ s.val = cells t row.val := by
  have cap := t.starts.property
  obtain ⟨next,add,wadd,is⟩ := Straight.plusSize row 1#usize (by change _ + 1 ≤ _; omega)
  have is : next.val = row.val + 1 := is
  have a : Slice.index_usize t.starts row = ok t.starts.val[row.val] := by
    simp [Slice.index_usize,List.getElem?_eq_getElem (show row.val < t.starts.val.length by omega)]
  have b : Slice.index_usize t.starts next = ok t.starts.val[row.val + 1] := by simp [Slice.index_usize,is,h]
  have le : t.starts.val[row.val].val ≤ t.starts.val[row.val + 1].val :=
    List.pairwise_iff_getElem.mp shaped.ordered _ _ _ _ (by omega)
  have most := shaped.inside _ (List.getElem_mem h)
  obtain ⟨s,run,sv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨t.starts.val[row.val],t.starts.val[row.val + 1]⟩ t.entries.slice le most)
  refine ⟨s,?_,?_⟩
  · simp only [RaggedTable.row,a,add,wadd,bind_ok,alloc.vec.Vec.index]
    first
      | exact (Straight.pass b _).trans run
      | exact (Straight.pass rfl _).trans ((Straight.pass b _).trans run)
  · rw [sv]
    simp [cells,List.slice,List.drop_take,h,show row.val < t.starts.val.length by omega]
    rfl

/-- The scan gives the marked positions in order, whatever the vector held before. -/
theorem dense_scan (t : RaggedTable Bool) (shaped : Shaped t) (v : alloc.vec.Vec Position)
    (few : (marked t).length ≤ Std.Usize.max) : ∃ v', (do
      let v ← alloc.vec.Vec.clear v
      let m ← RaggedTable.iter t
      let i ← Iterator.enumerate.trait_default (IteratorMap (IteratorRange core.iter.range.StepUsize)
        (RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice Bool)) m
      RaggedSet.into_sorted_positions_loop i v) = ok v' ∧ v'.val.map place = marked t := by
  have cap := t.starts.property
  let last : Std.Usize := core.num.Usize.saturating_sub (Slice.len t.starts) 1#usize
  have lastv : last.val = t.starts.val.length - 1 := by
    simp only [last,core.num.Usize.saturating_sub,UScalar.saturating_sub]
    change (BitVec.ofNat _ (t.starts.val.length - 1)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Slice.len t.starts).bv.isLt
  obtain ⟨xs,run,vals⟩ := Iterator.Yields.range 0#usize last
  have small : ∀ x ∈ xs, x.val + 1 < t.starts.val.length := by
    intro x h
    have : x.val ∈ xs.map UScalar.val := List.mem_map_of_mem h
    rw [vals] at this
    have := List.mem_range'_1.mp this
    simp at this
    omega
  let g : Std.Usize → Slice Bool := fun x => if h : x.val + 1 < t.starts.val.length then (row_is t shaped x h).choose else .new Bool
  have gs : ∀ x ∈ xs, RaggedTable.row t x = ok (g x) ∧ (g x).val = cells t x.val := by
    intro x h
    simp only [g]
    rw [dite_eq_left (small x h)]
    exact (row_is t shaped x (small x h)).choose_spec
  have mapped := run.map (RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice Bool) t g (fun x h => by
    simp [RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice.call_mut,(gs x h).1])
  have count : xs.length = t.starts.val.length - 1 := by
    have := congrArg List.length vals
    simpa [lastv] using this
  obtain ⟨ps,rows,are⟩ := counted mapped 0#usize (by simp only [List.length_map,count]; change 0 + _ ≤ _; omega)
  have all_ : (ps.flatMap fun p => columns p.1.val 0 p.2.val) = marked t := by
    have rowsv : (xs.map g).map (·.val) = (List.range' 0 (t.starts.val.length - 1)).map (cells t) := by
      rw [show List.range' 0 (t.starts.val.length - 1) = xs.map UScalar.val by rw [vals,lastv]; simp,List.map_map,List.map_map]
      exact List.map_congr_left fun x h => (gs x h).2
    have pairs : ps.map (fun p => (p.1.val,p.2.val)) = (List.range' 0 (t.starts.val.length - 1)).map fun r => (r,cells t r) := by
      have := congrArg (List.map fun p : Nat × Slice Bool => (p.1,p.2.val)) are
      rw [List.map_map] at this
      refine this.trans ?_
      have zipped (ns : List Nat) (l : List (Slice Bool)) :
          (ns.zip l).map (fun p => (p.1,p.2.val)) = ns.zip (l.map (·.val)) := by simp [List.zip_map_right]
      rw [zipped,rowsv,List.length_map,count]
      change (List.range' 0 _).zip _ = _
      generalize List.range' 0 _ = l
      clear run rowsv zipped
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    have := congrArg (List.flatMap fun p : Nat × List Bool => columns p.1 0 p.2) pairs
    rwa [List.flatMap_map,List.flatMap_map] at this
  obtain ⟨v',run,is⟩ := scan ps _ (alloc.vec.Vec.new Position) rows (by rw [all_]; simpa using few)
  refine ⟨v',?_,by rw [is,all_]; simp⟩
  simp only [alloc.vec.Vec.clear,RaggedTable.iter,RaggedTable.row_count,Iterator.map.default,Iterator.enumerate.trait_default,
    Iterator.enumerate.default,bind_ok,bind_tc_ok]
  exact run

/-! ### Sorting -/

private def below (a b : Position) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

private theorem position_lt (a b : Position) :
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).partialOrdInst.lt a b = ok (below a b) := by
  change core.cmp.PartialOrd.lt_body
    (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdUsize.partialOrdInst core.cmp.OrdUsize.partialOrdInst) a b = _
  have part (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,below,liftFun2,lift,part,bind_ok,bind_tc_ok]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h]
  · rcases Nat.lt_trichotomy s.val t.val with k | k | k
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ s.val < t.val by omega]
  · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]

private theorem sparse_sort (ps : Slice Position) (l : List (Nat × Nat)) (perm : (ps.val.map place).Perm l) (order : l.Pairwise before) :
    ∃ s, core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) ps = ok s ∧
      s.val.map place = l := by
  have lawful : (∀ a b, below a b = true → below b a = false) ∧
      (∀ a b c, below b a = false → below c b = false → below c a = false) := by
    constructor
    · intro a b h; simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
    · intro a b c h g; simp only [below,decide_eq_false_iff_not] at *; omega
  obtain ⟨s,run,same,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ ps below ⟨position_lt,lawful⟩)
  refine ⟨s,run,?_⟩
  have sorted : (s.val.map place).Pairwise fun a b => ¬ before b a := by
    refine List.pairwise_map.mpr (sorted.imp fun {a b} h => ?_)
    simpa [below,before,place] using h
  refine List.Perm.eq_of_pairwise (fun a b _ _ ab ba => ?_) sorted (order.imp fun {a b} h => ?_) ((same.map place).trans perm)
  · simp only [before] at ab ba
    apply Prod.ext <;> omega
  · simp only [before] at h ⊢
    omega

/-- However many positions a set holds, it gives them in row and column order: just the marked ones, once each. -/
theorem positions_in_order (set : RaggedSet) (shaped : Shaped set.marks)
    (same : (set.positions.val.map place).Perm (marked set.marks)) :
    ∃ v, RaggedSet.into_sorted_positions set = ok v ∧ v.val.map place = marked set.marks ∧
      (v.val.map place).Pairwise before := by
  have few : (marked set.marks).length ≤ Std.Usize.max := by
    rw [← same.length_eq,List.length_map]
    exact set.positions.property
  suffices h : ∃ v, RaggedSet.into_sorted_positions set = ok v ∧ v.val.map place = marked set.marks by
    obtain ⟨v,run,is⟩ := h
    exact ⟨v,run,is,is ▸ marked_ordered _⟩
  obtain ⟨s,sorted,sv⟩ := sparse_sort (alloc.vec.Vec.deref_mut set.positions).1 _ same (marked_ordered _)
  obtain ⟨w,scanned,wv⟩ := dense_scan set.marks shaped set.positions few
  obtain ⟨log,logs⟩ : ∃ o, core.num.Usize.checked_ilog2 (alloc.vec.Vec.len set.positions) = ok o := by
    unfold core.num.Usize.checked_ilog2
    split
    · exact ⟨_,rfl⟩
    · next h =>
      obtain ⟨n,run,_⟩ := Straight.result (core.num.Usize.ilog2.spec _ h)
      exact ⟨some n,by rw [run]; simp only [bind_ok]⟩
  unfold RaggedSet.into_sorted_positions
  simp only [logs,bind_ok,bind_tc_ok,lift]
  split
  · refine ⟨(alloc.vec.Vec.deref_mut set.positions).2 s,?_,?_⟩
    · exact Straight.pass sorted _
    · exact sv
  · exact ⟨w,scanned,wv⟩

#print axioms positions_in_order
end bald_ragged_table
