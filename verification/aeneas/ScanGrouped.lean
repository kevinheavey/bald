import ScanVisits
import BitMemory

/-! Which inputs stand in a group with an archive: `grouped`. GNU ld can come back to an archive in front of such an input after it has read the input. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_scan_order
namespace ScanGrouped
open ScanVisits (rankOf startOf)
open ScanReach (read)
open core.iter.traits.iterator
-- With overflow checks and without, a step has its own form.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The numbers lie as `new` puts them: ranks only go up, and each archive has the number of its first member. -/
structure Rows (o : ScanOrder) : Prop where
  size : o.start.val.length = o.rank.val.length
  up : ∀ i j, i ≤ j → j < o.rank.val.length → rankOf o i ≤ rankOf o j
  first : ∀ i, i < o.rank.val.length → startOf o i ≤ i
  whole : ∀ i k, i < o.rank.val.length → startOf o i ≤ k → k ≤ i → startOf o k = startOf o i

/-- The driver said that input `i` stands in a group. It says so for each input between `--start-group` and `--end-group`. -/
def Told (o : ScanOrder) (i : Nat) : Prop := ∃ w, o.explicit_groups.val[i / 64]? = some w ∧ w.bv.getLsbD (i % 64) = true

/-- Another archive or file has the rank of input `i`. -/
def Partner (o : ScanOrder) (i j : Nat) : Prop := j < o.rank.val.length ∧ rankOf o j = rankOf o i ∧ startOf o j ≠ startOf o i

theorem bit_exact (i : Std.Usize) (w : Std.U64) :
    ScanOrder.grouped.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once i w = ok (w.bv.getLsbD (i.val % 64)) := by
  obtain ⟨r,rem,er⟩ := Straight.result (UScalar.rem_spec i (y := 64#usize) (by decide))
  have er : r.val = i.val % 64 := er
  have low : r.val < 64 := by omega
  unfold ScanOrder.grouped.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once
  have last : (w &&& (⟨BitVec.twoPow 64 r.val⟩ : Std.U64) != 0#u64) = w.bv.getLsbD (i.val % 64) := by
    have := BitMemory.tested w r.val low
    rw [← er]
    cases h : w.bv.getLsbD r.val <;> simp_all
  refine (Straight.pass rem _).trans ?_
  have rest : (do
      let i2 ← Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand w ⟨BitVec.twoPow 64 r.val⟩
      ok (i2 != 0#u64)) = ok (w.bv.getLsbD (i.val % 64)) := by
    refine (Straight.pass (x := w &&& ⟨BitVec.twoPow 64 r.val⟩) ?_ _).trans (congrArg ok last)
    rfl
  first
  | exact (Straight.pass (BitMemory.shifted r low) _).trans rest
  | exact (Straight.pass (congrArg ok (BitMemory.wrapped r low)) _).trans rest

/-- The search for the input after the archive of input `i`. -/
theorem end_exact (o : ScanOrder) (rows : Rows o) (i n : Std.Usize) (hn : n.val = o.rank.val.length) (s : Std.U32) :
    ∃ e j, Iterator.find.default (IteratorRange core.iter.range.StepUsize)
        ScanOrder.grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool ⟨i,n⟩ (o,s) = ok (e,j) ∧
      (∀ x, e = some x → i.val ≤ x.val ∧ x.val < o.rank.val.length ∧ startOf o x.val ≠ s.val ∧ ∀ k, i.val ≤ k → k < x.val → startOf o k = s.val) ∧
      (e = none → ∀ k, i.val ≤ k → k < o.rank.val.length → startOf o k = s.val) := by
  obtain ⟨xs,yields,nums⟩ := Iterator.Yields.range i n
  have inside : ∀ x ∈ xs, i.val ≤ x.val ∧ x.val < o.rank.val.length := fun x mem => by
    have := List.mem_map_of_mem (f := UScalar.val) mem
    rw [nums,List.mem_range'_1] at this
    omega
  obtain ⟨j,run,_⟩ := yields.find ScanOrder.grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool (o,s) (fun x => startOf o x.val != s.val) fun x mem => by
    obtain ⟨y,look,ey⟩ := read o.start x (rows.size ▸ (inside x mem).2)
    show ScanOrder.grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut (o,s) x = _
    unfold ScanOrder.grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut
    refine (Straight.pass look _).trans (congrArg (fun b => ok (b,(o,s))) ?_)
    have : y = s ↔ startOf o x.val = s.val := by
      change y = s ↔ (o.start.val[x.val]?.map (·.val)).getD 0 = s.val
      rw [← ey]; exact UScalar.eq_equiv y s
    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,this]
  refine ⟨_,j,run,fun x found => ?_,fun none_ k low high => ?_⟩
  · obtain ⟨yes,front,back,eq,all⟩ := List.find?_eq_some_iff_append.mp found
    have mem : x ∈ xs := by rw [eq]; simp
    refine ⟨(inside x mem).1,(inside x mem).2,by simpa using yes,fun k low high => ?_⟩
    have up : (xs.map UScalar.val).Pairwise (· < ·) := by rw [nums]; exact List.pairwise_lt_range'
    have there : k ∈ xs.map UScalar.val := by rw [nums,List.mem_range'_1]; have := (inside x mem).2; omega
    rw [eq] at up there
    rw [List.map_append,List.map_cons] at up there
    rcases List.mem_append.mp there with h | h
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
      simpa using all y my
    · rcases List.mem_cons.mp h with h | h
      · omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp up).2.1).1 k h
        omega
  · have there : k ∈ xs.map UScalar.val := by rw [nums,List.mem_range'_1]; omega
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp there
    simpa using List.find?_eq_none.mp none_ y my

open Classical in
/-- **`grouped` says yes** for an input in a group of the command line, and for one that has the rank of another archive or file. -/
theorem grouped_exact (o : ScanOrder) (rows : Rows o) (i : Std.Usize) (hi : i.val < o.rank.val.length) :
    ∃ b, ScanOrder.grouped o i = ok b ∧ (b = true ↔ Told o i.val ∨ ∃ j, Partner o i.val j) := by
  obtain ⟨q,div,eq⟩ := UScalar.div_spec i (y := 64#usize) (by decide)
  have eq : q.val = i.val / 64 := eq
  have told : core.option.Option.is_some_and ScanOrder.grouped.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool
      (o.explicit_groups.val[q.val]?) i = ok (decide (Told o i.val)) := by
    unfold core.option.Option.is_some_and
    cases h : o.explicit_groups.val[q.val]? with
    | none =>
      refine congrArg ok (decide_eq_false ?_).symm
      rintro ⟨w,hw,_⟩
      rw [← eq,h] at hw
      cases hw
    | some w =>
      refine (bit_exact i w).trans (congrArg ok ?_)
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      unfold Told
      rw [← eq,h]
      simp
  obtain ⟨s,look,es⟩ := read o.start i (rows.size ▸ hi)
  obtain ⟨r,rank,er⟩ := read o.rank i hi
  have es : s.val = startOf o i.val := es
  have er : r.val = rankOf o i.val := er
  obtain ⟨e,j,run,found,missed⟩ := end_exact o rows i (alloc.vec.Vec.len o.rank) (by simp) s
  have low := rows.first i.val hi
  -- An archive or file with the same rank ends right before this one or starts right behind it.
  have near (p : Nat) (partner : Partner o i.val p) : (0 < s.val ∧ rankOf o (s.val - 1) = rankOf o i.val) ∨ ∃ x, e = some x ∧ rankOf o x.val = rankOf o i.val := by
    obtain ⟨hp,same,other⟩ := partner
    by_cases before : p < i.val
    · have : p < startOf o i.val := by
        by_contra h
        exact other (rows.whole i.val p hi (by omega) (by omega))
      refine .inl ⟨by omega,?_⟩
      have := rows.up p (s.val - 1) (by omega) (by omega)
      have := rows.up (s.val - 1) i.val (by omega) hi
      omega
    · refine .inr ?_
      cases h : e with
      | none => exact absurd (missed h p (by omega) hp) (es ▸ other)
      | some x =>
        obtain ⟨ge,lt,_,all⟩ := found x h
        have le : x.val ≤ p := by
          by_contra c
          exact (es ▸ other) (all p (by omega) (by omega))
        have := rows.up i.val x.val ge lt
        have := rows.up x.val p le hp
        exact ⟨x,rfl,by omega⟩
  have back (x : Std.Usize) (h : e = some x) (same : rankOf o x.val = rankOf o i.val) : Partner o i.val x.val :=
    ⟨(found x h).2.1,same,es ▸ (found x h).2.2.1⟩
  have front (pos : 0 < s.val) (same : rankOf o (s.val - 1) = rankOf o i.val) : Partner o i.val (s.val - 1) := by
    refine ⟨by omega,same,fun h => ?_⟩
    have := rows.first (s.val - 1) (by omega)
    omega
  have behind : core.option.Option.is_some_and ScanOrder.grouped.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool e (o,r) =
      ok (decide (∃ x, e = some x ∧ rankOf o x.val = rankOf o i.val)) := by
    unfold core.option.Option.is_some_and
    cases h : e with
    | none => exact congrArg ok (decide_eq_false (by simp)).symm
    | some x =>
      obtain ⟨y,look,ey⟩ := read o.rank x (found x h).2.1
      refine (Straight.pass look _).trans (congrArg ok ?_)
      rw [decide_eq_decide,UScalar.eq_equiv,er,ey]
      simp [rankOf,ScanReach.rankOf,ProviderPick.scan]
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) (alloc.vec.Vec.deref o.explicit_groups) q = ok (o.explicit_groups.val[q.val]?) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]
  unfold ScanOrder.grouped
  refine ⟨decide (Told o i.val ∨ ∃ j, Partner o i.val j),?_,by simp⟩
  refine (Straight.pass div _).trans ((Straight.pass got _).trans ((Straight.pass told _).trans ?_))
  by_cases t : Told o i.val
  · simp [t]
  refine (ite_eq_right (by simp [t])).trans ((Straight.pass look _).trans ((Straight.pass rank _).trans ((Straight.pass run _).trans ?_)))
  by_cases pos : s > 0#u32
  · have pos' : 0 < s.val := pos
    have wide : (UScalar.cast .Usize s : Std.Usize).val = s.val := by simp
    obtain ⟨m,sub,wrap,em⟩ := Straight.minusSize (UScalar.cast .Usize s) 1#usize (by rw [wide]; exact pos')
    have em : m.val = s.val - 1 := by rw [em,wide]; rfl
    obtain ⟨y,look',ey⟩ := read o.rank m (by omega)
    have ey : y.val = rankOf o (s.val - 1) := by rw [ey,em]; rfl
    refine (ite_eq_left pos).trans ((Straight.pass (x := UScalar.cast .Usize s) rfl _).trans ?_)
    first
    | refine (Straight.pass sub _).trans ((Straight.pass look' _).trans ?_)
    | refine (Straight.pass (congrArg ok wrap) _).trans ((Straight.pass look' _).trans ?_)
    by_cases same : y = r
    · have same' : rankOf o (s.val - 1) = rankOf o i.val := by rw [← ey,← er,same]
      exact (ite_eq_left same).trans (congrArg ok (decide_eq_true (.inr ⟨_,front pos' same'⟩)).symm)
    · refine (ite_eq_right same).trans (behind.trans (congrArg ok ?_))
      rw [decide_eq_decide]
      refine ⟨fun ⟨x,h,eq⟩ => .inr ⟨_,back x h eq⟩,fun h => ?_⟩
      obtain ⟨p,partner⟩ := h.resolve_left t
      refine (near p partner).resolve_left fun h => same ((UScalar.eq_equiv _ _).mpr ?_)
      rw [ey,er,h.2]
  · refine (ite_eq_right pos).trans (behind.trans (congrArg ok ?_))
    rw [decide_eq_decide]
    refine ⟨fun ⟨x,h,eq⟩ => .inr ⟨_,back x h eq⟩,fun h => ?_⟩
    obtain ⟨p,partner⟩ := h.resolve_left t
    exact (near p partner).resolve_left fun h => pos h.1
#print axioms grouped_exact
end ScanGrouped
