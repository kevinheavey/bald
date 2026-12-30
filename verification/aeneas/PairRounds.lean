import PairRun

/-! The loading steps of the two rounds of the link in `PairWitness`. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen unroll_loop)

variable {g g' : Tracking}

/-- The visits of the two members that the scan loads. -/
def near_visit : Visit := ⟨5#u32, 0#u32, 1#u32⟩
def last_visit : Visit := ⟨5#u32, 0#u32, 2#u32⟩

/-- A round loads member `i`, whose row is `row e asks`. -/
theorem takes {t later : LazyTable} {q : SeedNeeds.Entry} {i start position : Std.Usize} {e : EntryRef} {asks : List EntryRef} {h : asks.length < 2}
    (row_ : members.call () i = ok (some (row e asks h))) (p : Provided) (vs : alloc.vec.Vec Visit) (v : Visit)
    (known : (e = one ∧ i = 1#usize ∧ held_by p 1#usize = some (1#usize, .Picked)) ∨ e = two)
    (start_ : t.order.archive_start i = ok start) (claim : bald_resolve_extract_chosen.Chosen.scan_pick t q i = ok false)
    {queue queue' : alloc.vec.Vec SeedNeeds.Entry} {cs cs' : AppendRows.Causes} {fl fl' : Slice Bool} (inside : i.val < fl.val.length) (flag : fl'.val = fl.val.set i.val true)
    (l : List Std.Usize) (rows_all : l.map (·.val) = ScanAppend.rowsOf (row e asks h) none)
    (asks_ : ∀ p, bald_resolve_extract_symbols.append_rows false ScanWitness.names ScanWitness.rows later (state g p vs v) (row e asks h) l () true i fl' queue cs = ok (.Ok (), cs', queue'))
    (gives_ : AppendRows.Gives ScanWitness.rows l l) :
    ∃ p' d', ServeScan.Takes (σ := Unit) members ScanWitness.names none t later () () true q i queue cs position fl (state g p vs v) (.Sparse ⟨[]⟩) (.Ok (some i))
      (state g p' vs v) cs' queue' fl' (.Sparse ⟨d'⟩) := by
  obtain ⟨p', d', raised⟩ := raised_ t start vs v p e asks h i known
  obtain ⟨c, cause⟩ : ∃ c, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer)) cs.deref position = ok c :=
    ⟨_, by simp only [core.slice.Slice.get]; rfl⟩
  refine ⟨p', d', inside, flag, .inr ⟨_, row_, none, state g p vs v, c, state g p vs v, none, start, .Lld, .Ok (), state g p' vs v, ?_, ?_, rfl, start_, ?_, raised,
    (), .Ok (), List Std.Usize, ScanWitness.rows, l, l, rfl, gives_, ?_, asks_ p', rfl⟩⟩
  · unfold bald_resolve_extract_chosen.Chosen.note_lld_pick
    exact (Straight.pass (x := false) rfl _).trans rfl
  · unfold bald_resolve_extract_chosen.reasons.Chosen.extraction_cause
    refine (Straight.pass cause _).trans ?_
    exact (Straight.pass (x := c) (by cases c <;> rfl) _).trans rfl
  · unfold bald_resolve_extract_chosen.Chosen.ordered_claim
    -- Only one of the two builds has the assertion.
    first
      | exact (Straight.pass claim _).trans rfl
      | exact (Straight.pass (x := true) rfl _).trans ((Straight.pass (x := ()) rfl _).trans ((Straight.pass claim _).trans rfl))
  · simpa using rows_all

theorem never_later (v : Visit) (known : v = near_visit ∨ v = last_visit) :
    core.cmp.PartialOrd.gt.trait_default bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit v v = ok false := by
  have equal : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp v v = ok (some Ordering.eq) := by
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp
    refine (Straight.pass (x := Ordering.eq) ?_ _).trans rfl
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp
    rcases known with rfl | rfl
    all_goals
      refine (Straight.pass (x := Ordering.eq) rfl _).trans ?_
      exact (Straight.pass (x := Ordering.eq) rfl _).trans rfl
  exact (Straight.pass equal _).trans rfl

/-- The loop notes that the member was loaded in this visit, the one in which the scan read it. -/
theorem notes (t : LazyTable) (p : Provided) (vs : alloc.vec.Vec Visit) (v : Visit) (d : List Std.Usize) (w : Waiting) (i : Std.Usize) {r : Row}
    (row_ : members.call () i = ok (some r)) (inside : i.val < vs.val.length) (read_ : t.order.read i = ok v) (known : v = near_visit ∨ v = last_visit)
    (noted : bald_resolve_group_passes.tracking.GroupTracking.extracted ScanWitness.names g t (i, v) r.1 r.2.1 r.2.2 () = ok g') :
    ∃ vs' : alloc.vec.Vec Visit, vs'.val.length = vs.val.length ∧
      bald_resolve_extract_drain.note_extracted members ScanWitness.names t (state g p vs v) () () (scanned w v (.Sparse ⟨d⟩)) v i = ok (state g' p vs' v, scanned w v (.Sparse ⟨d⟩)) := by
  obtain ⟨s, put, es⟩ := Straight.result (Slice.update_spec (alloc.vec.Vec.deref_mut vs).1 i v inside)
  refine ⟨(alloc.vec.Vec.deref_mut vs).2 s, by
    show s.val.length = _
    rw [es]; exact (congrArg List.length (Slice.set_val_eq ..)).trans List.length_set, ?_⟩
  unfold bald_resolve_extract_drain.note_extracted
  refine (Straight.pass (x := t.order) rfl _).trans ?_
  refine (Straight.pass (x := (some (alloc.vec.Vec.deref_mut vs).1, fun o => { state g p vs v with order := .Scan ((alloc.vec.Vec.deref_mut vs).2
    (match o with | some s2 => s2 | _ => (alloc.vec.Vec.deref_mut vs).1)) })) ?_ _).trans ?_
  · unfold bald_resolve_extract_chosen.Chosen.visits_mut
    exact (Straight.pass (x := alloc.vec.Vec.deref_mut vs) rfl _).trans rfl
  refine (Straight.pass (x := state g p ((alloc.vec.Vec.deref_mut vs).2 s) v) ((Straight.pass put _).trans rfl) _).trans ?_
  refine (Straight.pass read_ _).trans ?_
  refine (Straight.pass (never_later v known) _).trans ?_
  refine (Straight.pass (x := ((chosen g).load_at, scanned w v (.Sparse ⟨d⟩))) rfl _).trans ?_
  refine (Straight.pass row_ _).trans ?_
  refine (Straight.pass (x := (chosen g).map_walk) ?_ _).trans ?_
  · refine (Straight.pass (x := ()) rfl _).trans ?_
    refine (Straight.pass (x := 0#u32) (by rcases known with rfl | rfl <;> rfl) _).trans ?_
    exact (Straight.pass (x := ()) rfl _).trans rfl
  exact (Straight.pass noted _).trans rfl

theorem reads_visit : (∀ i : Std.Usize, i.val = 1 → order.read i = ok near_visit) ∧ (∀ i : Std.Usize, i.val = 3 → order.read i = ok last_visit) := by
  have r (i : Std.Usize) (h : i.val < 5) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.rank i = ok 5#u32 := by
    rw [alloc.vec.Vec.index_slice_index]
    rcases five_files h with e | e | e | e | e <;> simp [alloc.vec.Vec.index_usize, order, vec, e]
  constructor <;> intro i h <;> unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.read
  · refine (Straight.pass (r i (by omega)) _).trans ((Straight.pass (x := 1#u32) ?_ _).trans rfl)
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, h]
  · refine (Straight.pass (r i (by omega)) _).trans ((Straight.pass (x := 2#u32) ?_ _).trans rfl)
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, h]

theorem starts_in : (∀ i : Std.Usize, i.val = 1 → order.archive_start i = ok 1#usize) ∧ (∀ i : Std.Usize, i.val = 3 → order.archive_start i = ok 2#usize) := by
  constructor <;> intro i h <;> unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.archive_start
  · refine (Straight.pass (x := 1#u32) ?_ _).trans ?_
    · rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, h]
    · exact congrArg ok (UScalar.eq_of_val_eq (by rw [Std.U32.cast_Usize_val_eq]; rfl))
  · refine (Straight.pass (x := 2#u32) ?_ _).trans ?_
    · rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, h]
    · exact congrArg ok (UScalar.eq_of_val_eq (by rw [Std.U32.cast_Usize_val_eq]; rfl))

/-- The first two files pick input 1 for name 1, and it is the first member with the name. -/
theorem claims : (∀ x y, bald_resolve_extract_chosen.Chosen.scan_pick (table x y) ask 1#usize = ok false) ∧
    ∀ t, bald_resolve_extract_chosen.Chosen.scan_pick t next 3#usize = ok false := by
  constructor
  · intro x y
    obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 2#u32)
    have : i = 1#usize := UScalar.eq_of_val_eq ei
    subst this
    obtain ⟨n, h1, h2⟩ := ProviderPick.stored_exact (t := table x y) (e := one) (m := ⟨mem 2#u32, some (mem 2#u32)⟩)
      (by simp [ProviderPick.stored, table, vec, label, nameRef, one]) (by decide)
    unfold bald_resolve_extract_chosen.Chosen.scan_pick
    refine (ite_eq_right (by decide)).trans ?_
    refine (Straight.pass names_.1.2.1 _).trans ?_
    refine (ite_eq_left rfl).trans ?_
    refine (Straight.pass (x := mem 2#u32) ((Straight.pass h1 _).trans ((Straight.pass h2 _).trans rfl)) _).trans ?_
    exact (Straight.pass index _).trans rfl
  · intro t
    unfold bald_resolve_extract_chosen.Chosen.scan_pick
    refine (ite_eq_right (by decide)).trans ?_
    exact (Straight.pass names_.2.2.1 _).trans rfl

/-- Input 3 asks for nothing. -/
theorem nothing_asked (t : LazyTable) (c : Chosen) (i : Std.Usize) (fl : Slice Bool) (queue : alloc.vec.Vec SeedNeeds.Entry) (cs : AppendRows.Causes) (h) :
    bald_resolve_extract_symbols.append_rows false ScanWitness.names ScanWitness.rows t c (row two [] h) [0#usize] () true i fl queue cs = ok (.Ok (), cs, queue) := by
  unfold bald_resolve_extract_symbols.append_rows
  refine (Straight.pass (r := bald_input_types.FileId.from_usize_unchecked i) (x := 0#u32) rfl _).trans ?_
  unfold bald_resolve_extract_symbols.append_rows_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (([] : List Std.Usize), queue, cs)) ?_ _).trans ?_
  · unfold bald_resolve_extract_symbols.append_rows_loop.body
    refine (Straight.pass (x := (some 0#usize, [])) rfl _).trans ?_
    refine (Straight.pass (x := .StrongDef (spelling two)) (by simp [Slice.index_usize]) _).trans ?_
    refine (Straight.pass (x := some two) (by simp [Slice.index_usize]) _).trans ?_
    rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (.Ok (), cs, queue)) ?_ _).trans rfl
    unfold bald_resolve_extract_symbols.append_rows_loop.body
    exact (Straight.pass (x := (none, [])) rfl _).trans rfl
end PairWitness
