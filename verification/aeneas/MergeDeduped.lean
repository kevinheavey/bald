import MergeJoined
import MergeBudget
import MapRun

/-! `dedup_named` as a whole. If it returns, either the limits or the size of a shard stop the link, or each shard has merged
the tables of all names, and the tables that are expanded already come from the results of the shards. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard bald_layout_merge_types
variable {σ : Type} [Foreign σ]

theorem same_value {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem forall_at {A B : Type} {R : A → B → Prop} : ∀ {xs : List A} {ys : List B}, List.Forall₂ R xs ys → ∀ (j : Nat) (x : A), xs[j]? = some x → ∃ y, ys[j]? = some y ∧ R x y
  | _, _, .nil, j, x, at_ => by simp at at_
  | _, _, .cons (b := b) one rest, 0, x, at_ => by
    obtain rfl := (show _ = x by simpa using at_)
    exact ⟨b,rfl,one⟩
  | _, _, .cons one rest, j+1, x, at_ => by simpa using forall_at rest j x (by simpa using at_)

/-- A collected map has the answer for each element, in order. -/
theorem collected_at {T U F : Type} {fn : core.ops.function.FnMut F T U} {f : F} (still : ∀ {x o f'}, fn.call_mut f x = ok (o,f') → f' = f) {s : Slice T}
    {v : alloc.vec.Vec U} (ran : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter T) fn)
      (core.iter.traits.collect.FromIteratorVec U) ⟨⟨s,0⟩,f⟩ = ok v) :
    ∀ (j : Nat) (x : T), s.val[j]? = some x → ∃ y, v.val[j]? = some y ∧ fn.call_mut f x = ok (y,f) := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at ran
  obtain ⟨l,all,ran⟩ := bound ran
  split at ran
  · obtain rfl := same_value ran
    obtain ⟨ys,each,rfl⟩ := MapRun.collected still (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice s 0) all
    intro j x at_
    simp only [List.drop_zero] at each
    obtain ⟨y,here,call⟩ := forall_at each j x at_
    exact ⟨y,by simpa using here,call⟩
  · simp at ran

/-- What `dedup_named` needs of the names, for the sections that own a table. -/
structure NamesFit {n : Std.Usize} (scans : DedupScans n) (names : MergeNames) (g : FragStage → Nat) (owners : List MergeInputId) : Prop where
  each : ∀ id ∈ owners, ∃ sec st align ni most, scans.sections.val[place id]? = some sec ∧ GoodScan sec st g ∧ (∀ f ∈ st, 0 < f.len.val) ∧
    startOf st st.length ≤ (bytesIn names.merge_data.deref (place id)).val.length ∧ names.sec_align.val[place id]? = some align ∧ (∃ k, align.val = 2^k) ∧
    names.sec_ni.val[place id]? = some ni ∧ ni.val < names.names.val.length ∧ names.name_align.val[ni.val]? = some most ∧ align.val ≤ most.val
  /-- The numbers of fragments and bytes that `merge_names` adds up. -/
  fits : (names.representative_frags_by_name.val.map (·.val)).sum ≤ Std.Usize.max
  records : (owners.map (slotsOf scans.sections.val)).sum ≤ (names.representative_frags_by_name.val.map (·.val)).sum
  spans : (owners.map fun id => (bytesIn names.merge_data.deref (place id)).val.length).sum ≤ names.representative_bytes.val

/-- What the shards read. -/
def inputsOf {n : Std.Usize} (scans : DedupScans n) (names : MergeNames) (owners : alloc.vec.Vec MergeInputId) (starts : alloc.vec.Vec Std.Usize) : ShardInputs n :=
  { tables := owners.deref, starts := starts.deref, scans := scans.sections.deref, names := names.sec_ni.deref, aligns := names.sec_align.deref }

/-- What every shard leaves: an end and an alignment for each name, and results that are right while the end is below the limit. -/
def Left {K : Type} {n : Std.Usize} (shards : List ShardDedup) (i : ShardInputs n) (words : List Nat) (limit : Nat)
    (Place : Share → Owned K → FragScan → Nat → Bool → Prop) (count names : Nat) : Prop :=
  shards.length = count ∧ ∀ sh : Std.Usize, sh.val < count → ∃ (s : ShardDedup) (cost : Nat → Nat), shards[sh.val]? = some s ∧ s.sizes.val.length = names ∧ s.aligns.val.length = names ∧
    Upto (M := Unit) i sh words limit cost Place (fun _ _ _ => True) i.tables.val.length s.sizes.val s.aligns.val ()

theorem forget {M K : Type} {n : Std.Usize} {i : ShardInputs n} {sh : Std.Usize} {words : List Nat} {limit k : Nat} {cost : Nat → Nat}
    {Place : Share → Owned K → FragScan → Nat → Bool → Prop} {Holds : M → Nat → List (Owned K) → Prop} {ends aligns : List Std.U64} {m : M}
    (h : Upto i sh words limit cost Place Holds k ends aligns m) : Upto (M := Unit) i sh words limit cost Place (fun _ _ _ => True) k ends aligns () :=
  ⟨h.small,fun v top at_ lt => by obtain ⟨kept,book,_,all⟩ := h.found v top at_ lt; exact ⟨kept,book,trivial,all⟩,h.align,h.given⟩

/-- The results of table `j`. -/
def ResultsOf {α : Type} (all : List α) (starts : List Std.Usize) (j : Nat) (w : List α) : Prop :=
  ∃ a b, starts[j]? = some a ∧ starts[j+1]? = some b ∧ w = (all.drop a.val).take (b.val - a.val)

theorem range_window {α : Type} {v : alloc.vec.Vec α} {a b : Std.Usize} :
    Gives (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v { start := a, «end» := b }) fun w => w.val = (v.val.drop a.val).take (b.val - a.val) := by
  intro w ran
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · have := (show _ = w by simpa using ran)
    rw [← this]
    simp only [Slice.from_val,List.slice]
    rfl
  · simp at ran

/-- The table of a section in the exact route. -/
def FromExact {n : Std.Usize} (storage : bald_input_storage.LinkStorage) (scans : List (ScanSec n)) (exact : List ExactResult) (starts : List Std.Usize)
    (j : Nat) (id : MergeInputId) (t : Slice MergeFrag) : Prop :=
  ∃ (sec : ScanSec n) (w : Slice ExactResult), scans[place id]? = some sec ∧ ResultsOf exact starts j w.val ∧
    expand_table P.Insts.CoreOpsFunctionFnPairOrderedFragShared0ExactResultMergeFrag storage sec w exact_fragment = ok t

/-- The table of a section in the hashed route, with these bases. -/
def FromHashed {n shards : Std.Usize} (bases : Array Std.U32 shards) (storage : bald_input_storage.LinkStorage) (scans : List (ScanSec n)) (results : List Std.U32) (starts : List Std.Usize)
    (j : Nat) (id : MergeInputId) (t : Slice MergeFrag) : Prop :=
  ∃ (sec : ScanSec n) (w : Slice Std.U32), scans[place id]? = some sec ∧ ResultsOf results starts j w.val ∧
    expand_results storage sec w bases = ok t

theorem exact_table {SHARDS OFFSETS : Std.Usize} (exact) (starts : alloc.vec.Vec Std.Usize) (storage) (scans : alloc.vec.Vec (ScanSec OFFSETS)) (j : Std.Usize) (id : MergeInputId)
    (few : j.val + 1 ≤ Std.Usize.max) :
    Gives (dedup_named.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call SHARDS OFFSETS (exact,starts,storage,scans) (j,id))
      (FromExact storage scans.val exact.val starts.val j.val id) := by
  unfold dedup_named.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call
  refine Gives.step fun a a_ => ?_
  obtain ⟨next,run,wraps,sum⟩ := Straight.plusSize j 1#usize few
  simp only [run,wraps,lift,bind_ok]
  refine Gives.step fun b b_ => Gives.step fun w w_ => Gives.step fun p p_ => Gives.step fun sec sec_ => fun t ran => ?_
  have b_ := got b b_
  rw [sum] at b_
  have sec_ := got sec sec_
  rw [(index_place id).gives' p p_] at sec_
  exact ⟨sec,w,sec_,⟨a,b,got a a_,b_,range_window w w_⟩,ran⟩

theorem hashed_table {SHARDS OFFSETS : Std.Usize} (deferred : alloc.vec.Vec Bool) (results) (starts : alloc.vec.Vec Std.Usize) (storage) (scans : alloc.vec.Vec (ScanSec OFFSETS))
    (j : Std.Usize) (id : MergeInputId) (few : j.val + 1 ≤ Std.Usize.max) :
    Gives (dedup_named.closure_5.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call SHARDS OFFSETS (deferred,results,starts,storage,scans) (j,id))
      fun t => ∃ late, deferred.val[j.val]? = some late ∧ (late = true → t.val = []) ∧
        (late = false → FromHashed (Array.repeat SHARDS 0#u32) storage scans.val results.val starts.val j.val id t) := by
  unfold dedup_named.closure_5.Insts.CoreOpsFunctionFnTuplePairUsizeShared1MergeInputIdMut2SliceMergeFrag.call
  dsimp only
  refine Gives.step fun late late_ => ?_
  have late_ := got late late_
  cases late with
  | true => exact Gives.ret ⟨_,late_,fun _ => by simp,fun no => by cases no⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨next,run,wraps,sum⟩ := Straight.plusSize j 1#usize few
    simp only [run,wraps,lift,bind_ok]
    refine Gives.step fun a a_ => Gives.step fun b b_ => Gives.step fun w w_ => Gives.step fun p p_ => Gives.step fun sec sec_ => fun t ran => ?_
    have b_ := got b b_
    rw [sum] at b_
    have sec_ := got sec sec_
    rw [(index_place id).gives' p p_] at sec_
    exact ⟨_,late_,fun no => (by cases no),fun _ => ⟨sec,w,sec_,⟨a,b,got a a_,b_,range_window w w_⟩,ran⟩⟩

/-- A table is expanded later if its name is not allocated. -/
theorem marked_late {SHARDS OFFSETS : Std.Usize} (kept : alloc.vec.Vec Bool) (ids : alloc.vec.Vec MergeNameId) (id : MergeInputId) :
    Gives ((dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool SHARDS OFFSETS).call_mut (kept,ids) id) fun r => r.2 = (kept,ids) ∧
      ∃ ni b, ids.val[place id]? = some ni ∧ kept.val[ni.val]? = some b ∧ r.1 = !b := by
  show Gives (dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool.call_mut SHARDS OFFSETS (kept,ids) id) _
  unfold dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool.call_mut
  refine Gives.step fun p p_ => Gives.step fun ni ni_ => Gives.step fun q q_ => Gives.step fun b b_ => Gives.ret ⟨rfl,ni,b,?_,?_,?_⟩
  · have ni_ := got ni ni_
    rwa [(index_place id).gives' p p_] at ni_
  · have b_ := got b b_
    unfold MergeNameId.index at q_
    obtain rfl := same_value q_
    rwa [small_size ni] at b_
  · cases b <;> rfl

/-- The check on the sizes of the shards. -/
theorem sizes_checked {SHARDS OFFSETS : Std.Usize} (shards : Slice ShardDedup) :
    Gives (core.slice.iter.IteratorSliceIter.any (dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool SHARDS OFFSETS) ⟨shards,0⟩ ())
      fun r => r.1 = false → ∀ s ∈ shards.val, ∀ top ∈ s.sizes.val, top.val < 2^31 + 1 := by
  have big (s : ShardDedup) : (dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool SHARDS OFFSETS).call_mut () s =
      ok (s.sizes.val.any fun top => decide (2^31 < top.val),()) := by
    show dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool.call_mut SHARDS OFFSETS () s = _
    unfold dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool.call_mut
    simp only [core.slice.Slice.iter,bind_ok]
    obtain ⟨j,run,_⟩ := (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice s.sizes.deref 0).any
      (dedup_named.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared3U64Bool SHARDS OFFSETS) () (fun top => decide (2^31 < top.val)) (fun top _ => by
        show dedup_named.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared3U64Bool.call_mut SHARDS OFFSETS () top = _
        unfold dedup_named.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared3U64Bool.call_mut
        simp only [result_owned,lift,bind_ok]
        rfl)
    unfold core.slice.iter.IteratorSliceIter.any
    rw [run]
    simp [read_vec]
  obtain ⟨j,run,_⟩ := (Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofSlice shards 0).any
    (dedup_named.closure_3.Insts.CoreOpsFunctionFnMutTupleShared1ShardDedupBool SHARDS OFFSETS) () _ (fun s _ => big s)
  intro r ran none_ s ms top mt
  unfold core.slice.iter.IteratorSliceIter.any at ran
  rw [run] at ran
  obtain rfl := (show (_,_) = r by simpa using ran)
  dsimp only at none_
  have one := List.any_eq_false.mp none_ s (by simpa using ms)
  have two : top.val ≤ 2^31 := by have : ∀ x ∈ s.sizes.val, x.val ≤ 2^31 := by simpa using one
                                  exact this top mt
  omega

/-- The tables of the shards compared bytes, not hashes. So it does for all but links with many or long strings. -/
def Bytewise (SHARDS : Std.Usize) {n : Std.Usize} (storage : bald_input_storage.LinkStorage) (scans : DedupScans n) (names : MergeNames) (d : PreDedupN n) (starts : alloc.vec.Vec Std.Usize) : Prop :=
  ∃ exact : List ExactResult, Left d.shards.val (inputsOf scans names d.frag_table_sections starts) (exact.map (·.1.val)) (2^32)
      (fun x => PlacedExact (bytesIn names.merge_data.deref x.section.val) x.long x.align.val) SHARDS.val names.names.val.length ∧
    d.deferred.val = List.replicate d.frag_table_sections.val.length false ∧
    ∀ (j : Nat) (id : MergeInputId), d.frag_table_sections.val[j]? = some id → ∃ t, d.frag_tables.val[j]? = some t ∧
      FromExact storage scans.sections.val exact starts.val j id t

/-- What `dedup_named` returns. The words of the hashed route stay in the result, for the tables that are expanded later. -/
structure Deduped {SHARDS n : Std.Usize} (storage : bald_input_storage.LinkStorage) (scans : DedupScans n) (names : MergeNames) (d : PreDedupN n)
    (starts : alloc.vec.Vec Std.Usize) : Prop where
  scanned : d.scanned = scans.sections
  sec_ni : d.sec_ni = names.sec_ni
  names_ : d.names = names.names
  meta_ : d.name_meta = names.name_meta
  aligns : d.name_align = names.name_align
  representatives : d.representatives = scans.representatives
  numbered : Numbered scans.representatives.val scans.representatives.val.length d.frag_table_of.val d.frag_table_sections.val
  tables : d.frag_tables.val.length = d.frag_table_sections.val.length
  /-- So the regions of a name in all shards fit in 64 bits. -/
  fits : ∃ budget : Nat → Nat, ((List.range SHARDS.val).map budget).sum < 3 * 2^62 ∧ ∀ (sh : Nat) (s : ShardDedup), d.shards.val[sh]? = some s → ∀ (v : Nat) (top a : Std.U64),
    s.sizes.val[v]? = some top → s.aligns.val[v]? = some a → 0 < top.val → top.val + max a.val 1 ≤ budget sh
  /-- One of the two routes. -/
  route :
    Bytewise SHARDS storage scans names d starts ∨
    (Left d.shards.val (inputsOf scans names d.frag_table_sections starts) (d.results.val.map (·.val)) (2^31+1)
        (fun x => Placed scans.hashed2 (bytesIn names.merge_data.deref x.section.val) x.long x.align.val) SHARDS.val names.names.val.length ∧
      d.result_start = starts ∧ (∀ s ∈ d.shards.val, ∀ top ∈ s.sizes.val, top.val < 2^31+1) ∧
      ∀ (j : Nat) (id : MergeInputId), d.frag_table_sections.val[j]? = some id → ∃ (t : Slice MergeFrag) (ni : MergeNameId) (kept : Bool), d.frag_tables.val[j]? = some t ∧
        names.sec_ni.val[place id]? = some ni ∧ names.name_alloc.val[ni.val]? = some kept ∧ d.deferred.val[j]? = some (!kept) ∧ (kept = false → t.val = []) ∧
        (kept = true → FromHashed (Array.repeat SHARDS 0#u32) storage scans.sections.val d.results.val starts.val j id t))

theorem named_sound {SHARDS OFFSETS : Std.Usize} (par : bald_par.Par) (storage : bald_input_storage.LinkStorage) (scans : DedupScans OFFSETS) (names : MergeNames)
    (g : FragStage → Nat) (wide : OFFSETS.val = SHARDS.val + 1) (small : scans.representatives.val.length + 1 < 2^32)
    (fixed : ∀ (i : Nat) (r r' : MergeInputId), scans.representatives.val[i]? = some r → scans.representatives.val[place r]? = some r' → place r' = place r)
    (back : ∀ (i : Nat) (r : MergeInputId), scans.representatives.val[i]? = some r → place r ≤ i)
    (fit : ∀ tables owners, Numbered scans.representatives.val scans.representatives.val.length tables owners → NamesFit scans names g owners) :
    Gives (dedup_named SHARDS par storage scans names) fun r => ∀ d, r = .Ok d → ∃ starts : alloc.vec.Vec Std.Usize,
      SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val ∧ Deduped (SHARDS := SHARDS) storage scans names d starts := by
  unfold dedup_named
  refine Gives.step fun _ _ => Gives.step (m := massert _) fun _ _ => Gives.step fun numbers numbers_ => ?_
  obtain ⟨table_of,owners⟩ := numbers
  have numbered := (number_tables_sound scans.representatives.deref (by rw [read_vec]; omega) (by rw [read_vec]; exact fixed) (by rw [read_vec]; exact back)).gives' _ numbers_
  rw [read_vec] at numbered
  dsimp only at numbered ⊢
  have fits := fit _ _ numbered
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.copied.default,core.iter.traits.iterator.Iterator.map.default,bind_ok]
  refine Gives.step fun fragments fragments_ => Gives.step fun most most_ => ?_
  have total : fragments.val = (names.representative_frags_by_name.val.map (·.val)).sum := by
    refine slice_sum names.representative_frags_by_name.deref _ (fun a b le => ?_) (by rw [read_vec]; exact fits.fits) fragments fragments_ |>.trans (by rw [read_vec])
    obtain ⟨c,run,wraps,sum⟩ := Straight.plusSize a b le
    first
      | exact fun c' ran => by rw [run] at ran; obtain rfl := (show c = c' by simpa using ran); exact sum
      | exact fun c' ran => by obtain rfl := same_value ran; exact (congrArg UScalar.val wraps).trans sum
  have most_ := slice_max _ most most_
  rw [read_vec,show most.getD 1#u64 = core.option.Option.unwrap_or most 1#u64 by cases most <;> rfl] at most_
  simp only [lift,bind_ok]
  refine Gives.step fun ok_ counted => ?_
  have bounded := (countable_sound _ _ _).gives' ok_ counted
  cases ok_ with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun d no => by cases no
  | true =>
    have bounded := bounded rfl
    simp only [ite_true]
    refine Gives.step fun heavy _ => Gives.step fun heavy' _ => Gives.step fun policy _ => Gives.step fun long _ => Gives.step fun compact _ => Gives.step fun estimate _ =>
      Gives.step fun caps _ => Gives.step fun starts starts_ => ?_
    -- The tables that own a scan, and where their results start.
    have few : owners.val.length ≤ scans.representatives.val.length := numbered.few
    have sized := bounded.few
    have here : ∀ id ∈ owners.deref.val, place id < scans.sections.deref.val.length := by
      intro id mem
      rw [read_vec] at mem ⊢
      obtain ⟨sec,_,_,_,_,at_,_⟩ := fits.each id mem
      exact (List.getElem?_eq_some_iff.mp at_).1
    have records := fits.records
    have made := (result_starts_sound owners.deref scans.sections.deref here (by rw [read_vec]; have : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
                                                                                 omega)
      (by simp only [read_vec]; omega)).gives' starts starts_
    simp only [read_vec] at made
    let i := inputsOf scans names owners starts
    have within : Within i g (bytesIn names.merge_data.deref) fragments.val names.representative_bytes.val (core.option.Option.unwrap_or most 1#u64).val := by
      refine ⟨bounded,fun id mem => ?_,?_,?_⟩
      · simp only [i,inputsOf,read_vec] at mem ⊢
        obtain ⟨sec,st,align,ni,top,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := fits.each id mem
        exact ⟨sec,st,align,h1,h2,h3,h4,h5,h6,h10.trans (most_ top (List.mem_of_getElem? h9))⟩
      · simp only [i,inputsOf,read_vec]; omega
      · simp only [i,inputsOf,read_vec]; exact fits.spans
    have starts' : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) i.starts.val := by simp only [i,inputsOf,read_vec]; exact made
    have named : ∀ id ∈ i.tables.val, ∃ ni, i.names.val[place id]? = some ni ∧ ni.val < names.names.val.length := by
      intro id mem
      simp only [i,inputsOf,read_vec] at mem ⊢
      obtain ⟨sec,st,align,ni,top,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := fits.each id mem
      exact ⟨ni,h7,h8⟩
    have room : SHARDS.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨share,takes,_,inside⟩ := tabled_shares (tabled_of_within within wide named starts') room
    have slots : (i.tables.val.map (slotsOf i.scans.val)).sum ≤ Std.Usize.max := by simp only [i,inputsOf,read_vec]; omega
    obtain ⟨budget,spare,spends⟩ := budgeted within wide
    -- What each shard gives, whichever words it writes.
    have each (sh : Std.Usize) (lt : sh.val < SHARDS.val) : ∃ cost : Nat → Nat, (∀ j x, Takes i sh j x → Sound x (cost j)) ∧
        ((List.range owners.val.length).map cost).sum < 2^63 ∧ (∀ j x, Takes i sh j x → x.start ≤ Std.Usize.max) ∧ ∀ (v : Nat) (top a : Std.U64) (ends aligns : List Std.U64), ends[v]? = some top → aligns[v]? = some a →
          (∀ (v : Nat) (top : Std.U64), ends[v]? = some top → top.val ≤ ((List.range owners.val.length).map cost).sum) →
          (∀ a ∈ aligns, a = 1#u64 ∨ ∃ j < owners.val.length, ∃ x, Takes i sh j x ∧ x.align = a) → 0 < top.val → top.val + max a.val 1 ≤ budget sh.val := by
      have size : i.tables.val.length = owners.val.length := by simp only [i,inputsOf,read_vec]
      obtain ⟨cost,whole,_,cheap,same_⟩ := shares_fit within (by omega) (takes sh lt)
      have same {j : Nat} {x : Share} (t : Takes i sh j x) : j < i.tables.val.length ∧ x = share sh.val j := by
        have in_ : j < i.tables.val.length := by obtain ⟨_,_,_,_,h,_⟩ := t; exact (List.getElem?_eq_some_iff.mp h).1
        exact ⟨in_,takes_same t (takes sh lt j in_)⟩
      refine ⟨cost,fun j x t => ?_,by rw [← size]; simpa [later] using cheap,fun j x t => ?_,fun v top a ends aligns h1 h2 low given some_ => ?_⟩
      · obtain ⟨in_,rfl⟩ := same t; exact sound_of_whole (whole j in_)
      · obtain ⟨in_,rfl⟩ := same t; have := inside sh.val lt j in_; omega
      · have low := low v top h1
        have spent := spends sh lt (share sh.val) (takes sh lt) (by rw [size,← same_]; omega)
        rw [size,← same_] at spent
        have aligned {j : Nat} {x : Share} (t : Takes i sh j x) : 1 ≤ x.align.val ∧ x.align.val ≤ (core.option.Option.unwrap_or most 1#u64).val := by
          obtain ⟨id,_,_,_,g1,g2,_,_,_,_,_,g8⟩ := t
          obtain ⟨_,_,al,_,_,_,_,g9,⟨k,pow⟩,le⟩ := within.each id (List.mem_of_getElem? g1)
          rw [g2,g9] at g8
          cases g8
          exact ⟨by rw [pow]; exact Nat.two_pow_pos k,le⟩
        have : max a.val 1 ≤ (core.option.Option.unwrap_or most 1#u64).val := by
          rcases given a (List.mem_of_getElem? h2) with rfl | ⟨j,_,x,t,rfl⟩
          · have : 0 < owners.val.length := by
              rcases Nat.eq_zero_or_pos owners.val.length with zero | pos
              · rw [zero] at low; simp at low; omega
              · exact pos
            exact (aligned (takes sh lt 0 (by omega))).1.trans (aligned (takes sh lt 0 (by omega))).2
          · have := aligned t; omega
        omega
    refine Gives.step fun last _ => Gives.step fun total _ => Gives.step fun total1 _ => Gives.step fun results _ => Gives.step fun total2 _ => Gives.step fun exact_ _ =>
      Gives.step fun numbers numbers_ => ?_
    obtain rfl := (show (⟨par,⟨0#usize,SHARDS⟩⟩ : rayon.range.Iter Std.Usize) = numbers by
      simpa [bald_par.Par.into_iter,core.ops.range.Range.Insts.RayonIterIntoParallelIteratorIterClause0_Item] using numbers_)
    simp only [rayon.iter.ParallelIterator.map.default,bind_ok]
    refine Gives.step fun shards shards_ => ?_
    obtain ⟨count,all⟩ := range_collected _ _ par SHARDS shards_
    have left (sh : Std.Usize) (lt : sh.val < SHARDS.val) : ∃ d cost, shards.val[sh.val]? = some d ∧ d.sizes.val.length = names.names.val.length ∧
        d.aligns.val.length = names.names.val.length ∧
        (long = true → ∃ m, Upto i sh (results.val.map fun w => w.1.val) (2^31+1) cost
          (fun x => Placed scans.hashed2 (bytesIn names.merge_data.deref x.section.val) x.long x.align.val) (HashedHolds names.merge_data.deref results.deref scans.hashed2)
          owners.val.length d.sizes.val d.aligns.val m) ∧
        (long = false → ∃ m, Upto i sh (exact_.val.map fun w => w.1.val) (2^32) cost
          (fun x => PlacedExact (bytesIn names.merge_data.deref x.section.val) x.long x.align.val) (ExactHolds names.merge_data.deref exact_.deref)
          owners.val.length d.sizes.val d.aligns.val m) ∧
        ∀ (v : Nat) (top a : Std.U64), d.sizes.val[v]? = some top → d.aligns.val[v]? = some a → 0 < top.val → top.val + max a.val 1 ≤ budget sh.val := by
      obtain ⟨cost,ready,cheap,near,close⟩ := each sh lt
      obtain ⟨d,here,ran⟩ := all sh lt
      obtain ⟨a,b,c,e⟩ := shard_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sh cost ready cheap near d ran
      have size : (alloc.vec.Vec.len names.names).val = names.names.val.length := by simp
      refine ⟨d,cost,here,a.trans size,b.trans size,c,e,fun v top al h1 h2 some_ => ?_⟩
      have same_ : i.tables.val.length = owners.val.length := by simp only [i,inputsOf,read_vec]
      cases long with
      | true => obtain ⟨m,up⟩ := c rfl; exact close v top al _ _ h1 h2 up.small up.given some_
      | false => obtain ⟨m,up⟩ := e rfl; exact close v top al _ _ h1 h2 up.small up.given some_
    have fits_ : ∃ budget : Nat → Nat, ((List.range SHARDS.val).map budget).sum < 3 * 2^62 ∧ ∀ (sh : Nat) (s : ShardDedup), shards.val[sh]? = some s → ∀ (v : Nat) (top a : Std.U64),
        s.sizes.val[v]? = some top → s.aligns.val[v]? = some a → 0 < top.val → top.val + max a.val 1 ≤ budget sh := by
      refine ⟨budget,spare,fun sh s h => ?_⟩
      have lt : sh < SHARDS.val := by rw [← count]; exact (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨u,rfl⟩ : ∃ u : Std.Usize, u.val = sh := ⟨Usize.ofNatCore sh (by scalar_tac),by simp⟩
      obtain ⟨d,_,here,_,_,_,_,close⟩ := left u lt
      rw [h] at here
      cases here
      exact close
    clear all each takes inside spends
    have tabled (j : Nat) (id : MergeInputId) (at_ : owners.val[j]? = some id) : j + 1 ≤ Std.Usize.max := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      have : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
      omega
    have width : i.tables.val.length = owners.val.length := by simp only [i,inputsOf,read_vec]
    split
    · rename_i hashed
      refine Gives.step fun over over_ => ?_
      obtain ⟨over,rest⟩ := over
      have limit := sizes_checked shards.deref _ over_
      dsimp only at limit
      change Gives (ite _ _ _) _
      split
      · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun d no => by cases no
      · rename_i fine
        have limit := limit (by simpa using fine)
        rw [read_vec] at limit
        refine Gives.step fun ii ii_ => Gives.step fun results1 results1_ => Gives.step fun deferred deferred_ => Gives.step fun it it_ => Gives.step fun en en_ =>
          Gives.step fun frag_tables frag_tables_ => Gives.ret fun d is => ?_
        obtain rfl := same_value (show ok results = ok ii from ii_)
        obtain rfl := same_value (show ok (⟨par,owners.slice⟩ : rayon.slice.Iter MergeInputId) = ok it from it_)
        obtain rfl := same_value (show ok (⟨⟨par,owners.slice⟩⟩ : rayon.iter.enumerate.Enumerate (rayon.slice.Iter MergeInputId)) = ok en from en_)
        obtain rfl := core.result.Result.Ok.inj is
        have words : results1.val = results.val.map (·.1) := by
          obtain ⟨v,ran,is⟩ := ((Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.ofVec results).map
            P.Insts.CoreOpsFunctionFnMutTupleAtomicU32Align4U32U32 core.sync.atomic.AtomicU32Align4U32.into_inner (fun w => w.1) (fun w _ => by
              simp [P.Insts.CoreOpsFunctionFnMutTupleAtomicU32Align4U32U32,P.Insts.CoreOpsFunctionFnMutTupleAtomicU32Align4U32U32.call_mut,core.sync.atomic.AtomicU32Align4U32.into_inner])).collect
              (by rw [List.length_map]; exact results.slice.property)
          rw [results1_] at ran
          obtain rfl := same_value ran
          exact is
        have words' : results1.val.map (·.val) = results.val.map fun w => w.1.val := by rw [words,List.map_map]; rfl
        obtain ⟨tables,each⟩ := enumerated _ _ par owners.slice frag_tables_
        have marks := collected_at (fn := dedup_named.closure_4.Insts.CoreOpsFunctionFnMutTupleShared1MergeInputIdBool SHARDS OFFSETS) (fun {x o f'} ran => (marked_late _ _ _ _ ran).1) deferred_
        simp only [read_vec] at tables each marks
        refine ⟨starts,made,⟨rfl,rfl,rfl,rfl,rfl,rfl,numbered,tables,fits_,.inr ⟨⟨count,fun sh lt => ?_⟩,rfl,limit,fun j id at_ => ?_⟩⟩⟩
        · obtain ⟨s,cost,h1,h2,h3,h4,_,_⟩ := left sh lt
          obtain ⟨m,up⟩ := h4 hashed
          exact ⟨s,cost,h1,h2,h3,by dsimp only; rw [words']; exact width ▸ forget up⟩
        · obtain ⟨k,t,rfl,here,call⟩ := each j id at_
          obtain ⟨late,h1,h2,h3⟩ := hashed_table _ _ _ _ _ k id (tabled _ id at_) t call
          obtain ⟨b,h4,h5⟩ := marks _ id at_
          obtain ⟨_,ni,kept,h6,h7,eq⟩ := marked_late _ _ _ _ h5
          dsimp only at eq
          subst eq
          rw [h1] at h4
          obtain rfl := Option.some.inj h4
          exact ⟨t,ni,kept,here,h6,h7,h1,fun no => h2 (by rw [no]; rfl),fun yes => h3 (by rw [yes]; rfl)⟩
    · rename_i exact_route
      refine Gives.step fun it it_ => Gives.step fun en en_ => Gives.step fun frag_tables frag_tables_ => Gives.step fun deferred deferred_ => Gives.ret fun d is => ?_
      obtain rfl := same_value (show ok (⟨par,owners.slice⟩ : rayon.slice.Iter MergeInputId) = ok it from it_)
      obtain rfl := same_value (show ok (⟨⟨par,owners.slice⟩⟩ : rayon.iter.enumerate.Enumerate (rayon.slice.Iter MergeInputId)) = ok en from en_)
      obtain rfl := core.result.Result.Ok.inj is
      obtain ⟨tables,each⟩ := enumerated _ _ par owners.slice frag_tables_
      simp only [read_vec] at tables each
      refine ⟨starts,made,⟨rfl,rfl,rfl,rfl,rfl,rfl,numbered,tables,fits_,.inl ⟨exact_.val,⟨count,fun sh lt => ?_⟩,?_,fun j id at_ => ?_⟩⟩⟩
      · obtain ⟨s,cost,h1,h2,h3,_,h4,_⟩ := left sh lt
        obtain ⟨m,up⟩ := h4 (by simpa using exact_route)
        exact ⟨s,cost,h1,h2,h3,width ▸ forget up⟩
      · obtain ⟨v,ran,is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len owners) rfl)
        rw [deferred_] at ran
        obtain rfl := same_value ran
        simpa using is
      · obtain ⟨k,t,rfl,here,call⟩ := each j id at_
        exact ⟨t,here,exact_table _ _ _ _ k id (tabled _ id at_) t call⟩
#print axioms forget
#print axioms exact_table
#print axioms hashed_table
#print axioms marked_late
#print axioms sizes_checked
#print axioms named_sound
end bald_layout_bin_merge_dedup
