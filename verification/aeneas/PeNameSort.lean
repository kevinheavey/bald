import PeNameOrder
import PartialLoop
import StableLists

/-! Bald sorts contributions by output section and key, then those of one section and key by their whole names and import groups. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_order bald_par PartialLoop
namespace PeNameSort
set_option linter.unusedSimpArgs false

/-- A section in the output's order: its input section, its output section and its key. -/
abbrev Row := bald_pe_write_types.InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64

/-- What sorts the sections of one output section and key: a name, and a place among the import groups. -/
abbrev Second := Option (Slice Std.U8) × Std.Usize

def bytes (s : List Std.U8) : List Nat := s.map (·.val)

def bySecond : Second → Second → Ordering := compareLex (compareOn fun x => x.1.map fun s => bytes s.val) (compareOn fun x => x.2.val)
def byPlace : Row → Row → Ordering := compareLex (compareOn fun x => x.2.1.val) (compareOn fun x => x.2.2.val)

instance : Std.TransCmp bySecond := by unfold bySecond; infer_instance
instance : Std.TransCmp byPlace := by unfold byPlace; infer_instance

theorem text_is : ∀ a b : List Std.U8, PeNameOrder.text a b = compare (bytes a) (bytes b)
  | [], [] => rfl
  | [], y :: ys => by simp [PeNameOrder.text,bytes,List.compare_nil_cons,Nat.compare_eq_lt]
  | x :: xs, [] => by simp [PeNameOrder.text,bytes,List.compare_cons_nil,Nat.compare_eq_gt]
  | x :: xs, y :: ys => by
    rw [PeNameOrder.text_cons,text_is xs ys]
    simp only [bytes,List.map_cons,List.compare_cons_cons]

private theorem names (a b : Slice Std.U8) : Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b = ok (compare (bytes a.val) (bytes b.val)) := by
  rw [← text_is]
  unfold Slice.Insts.CoreCmpOrd.cmp PeNameOrder.text
  generalize compare a.val.length b.val.length = last
  induction List.zip a.val b.val with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldr_cons,ih,List.foldr_cons]
    simp only [core.cmp.impls.OrdU8.cmp,bind_ok]
    cases h : compare p.1.val p.2.val <;> simp_all

private theorem second_ok (x y : Second) : (Pair.Insts.CoreCmpOrd (core.option.Option.Insts.CoreCmpOrd (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8))) core.cmp.OrdUsize).cmp x y =
    ok (bySecond x y) := by
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  have rank : core.cmp.OrdUsize.cmp i j = ok (compare i.val j.val) := rfl
  change core.tuple.OrdPair.cmp _ _ _ _ = _
  unfold core.tuple.OrdPair.cmp
  simp only [rank]
  cases x with
  | none =>
    cases y with
    | none => simp [core.option.Option.Insts.CoreCmpOrd,core.option.Option.Insts.CoreCmpOrd.cmp,bySecond,compareLex,compareOn,bind_tc_ok]
    | some y =>
      simp [core.option.Option.Insts.CoreCmpOrd,core.option.Option.Insts.CoreCmpOrd.cmp,bySecond,compareLex,compareOn,bind_tc_ok]
      rfl
  | some x =>
    cases y with
    | none =>
      simp [core.option.Option.Insts.CoreCmpOrd,core.option.Option.Insts.CoreCmpOrd.cmp,bySecond,compareLex,compareOn,bind_tc_ok]
      rfl
    | some y =>
      simp only [core.option.Option.Insts.CoreCmpOrd,core.option.Option.Insts.CoreCmpOrd.cmp,Shared0A.Insts.CoreCmpOrd,Shared0A.Insts.CoreCmpOrd.cmp,names,Slice.Insts.CoreCmpOrd,
        bySecond,compareLex,compareOn,bind_ok,Option.map_some]
      change _ = ok ((compare (bytes x.val) (bytes y.val)).then _)
      cases compare (bytes x.val) (bytes y.val) <;> simp

instance {α : Type} (g : α → Second) : Std.TransCmp fun a b => bySecond (g a) (g b) where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := bySecond)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := bySecond)

theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], _, run => by
    obtain rfl := show [] = _ by simpa [each] using run
    exact .nil
  | x :: xs, _, run => by
    unfold each at run
    obtain ⟨y,one,run⟩ := bound run
    obtain ⟨l,two,run⟩ := bound run
    obtain rfl := show y :: l = _ by simpa using run
    exact .cons one (each_at two)

/-- **Sections of one output section and key sort stably by what `key` says.** -/
theorem sort_group_ok {F : Type} (fn : core.ops.function.Fn F bald_pe_write_types.InputSectionRef Second) (par : Par) (rows : Slice Row) (f : F)
    (one : ∀ a ∈ rows.val, ∀ b ∈ rows.val, a.2 = b.2) :
    Gives (sort_group fn par rows f) fun r => ∃ g : bald_pe_write_types.InputSectionRef → Second, (∀ a ∈ rows.val, fn.call f a.1 = ok (g a.1)) ∧
      r.val = StableLists.sorted (fun a b : Row => bySecond (g a.1) (g b.1)) rows.val := by
  unfold sort_group
  refine Gives.step fun it h1 => Gives.step fun m h2 => Gives.step fun pairs h3 => ?_
  obtain rfl : (⟨par,rows⟩ : rayon.slice.Iter Row) = it := by
    have : ok (⟨par,rows⟩ : rayon.slice.Iter Row) = ok it := h1
    simpa using this
  obtain rfl := show (⟨⟨par,rows⟩,f⟩ : rayon.iter.map.Map _ _) = m by simpa [rayon.iter.ParallelIterator.map.default] using h2
  have calls := each_at (ParLaws.collect_map (ParLaws.gives_iter par rows) _ _ h3)
  classical
  let g : bald_pe_write_types.InputSectionRef → Second := fun i => if h : ∃ x, fn.call f i = ok x then h.choose else (none,0#usize)
  have known : ∀ i x, fn.call f i = ok x → g i = x := fun i x h => by
    have some_ : ∃ x, fn.call f i = ok x := ⟨x,h⟩
    have same : ok x = ok some_.choose := h.symm.trans some_.choose_spec
    simp only [g,dite_eq_left some_]
    simpa using same.symm
  have called : ∀ (a : Row) (p : Second × bald_pe_write_types.InputSectionRef), (do let (o,i) ← fn.call f a.1; ok ((o,i),a.1)) = ok p → fn.call f a.1 = ok (g a.1) ∧ p = (g a.1,a.1) := fun a p h => by
    obtain ⟨x,run,rest⟩ := bound h
    obtain ⟨o,i⟩ := x
    rw [known _ _ run]
    exact ⟨run,by simpa using rest.symm⟩
  have pv : pairs.val = rows.val.map fun a => (g a.1,a.1) := by
    refine List.ext_getElem (by simp [calls.length_eq]) fun n h1 h2 => ?_
    have := (List.forall₂_iff_get.mp calls).2 n (by simpa using h2) h1
    rw [List.getElem_map]
    exact (called _ _ this).2
  have gv : ∀ a ∈ rows.val, fn.call f a.1 = ok (g a.1) := fun a m => by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    exact (called _ _ ((List.forall₂_iff_get.mp calls).2 n hn (by rw [← calls.length_eq]; exact hn))).1
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut pairs)) fun ⟨s,back⟩ h4 => ?_
  obtain ⟨rfl,rfl⟩ := show pairs.slice = s ∧ (fun s => ({ slice := s } : alloc.vec.Vec _)) = back by simpa [lift,alloc.vec.Vec.deref_mut] using h4
  refine Gives.step fun s1 h5 => ?_
  have is := StableLists.by_key (k := fun p : Second × bald_pe_write_types.InputSectionRef => p.1) (c := bySecond) (fun _ _ => rfl) second_ok s1 h5
  -- The sorted sections and their order.
  have sv : s1.val = (StableLists.sorted (fun a b : Row => bySecond (g a.1) (g b.1)) rows.val).map fun a => (g a.1,a.1) := by
    rw [is,show pairs.slice.val = _ from pv]
    exact (List.map_mergeSort (f := fun a : Row => (g a.1,a.1)) (r := fun a b => (bySecond (g a.1) (g b.1)).isLE) (s := fun a b => (bySecond a.1 b.1).isLE) fun _ _ _ _ => rfl).symm
  refine Gives.step fun ⟨im,left_⟩ h6 => ?_
  rw [ParLaws.iter_mut_ok] at h6
  obtain ⟨rfl,rfl⟩ := show (⟨par,rows⟩ : rayon.slice.IterMut Row) = im ∧ rayon.slice.IterMut.slice = left_ by simpa using h6
  have mine := ParLaws.gives_iter_mut par rows
  obtain ⟨par',zipped⟩ := ParLaws.zip_ok (left := rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT Row)
    (into := SharedDataVec.Insts.RayonIterIntoParallelIteratorIterSharedDataT (Second × bald_pe_write_types.InputSectionRef))
    (right := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Second × bald_pe_write_types.InputSectionRef)) (out := inferInstance) (z := ({ slice := s1 } : alloc.vec.Vec _))
    (fun par => (⟨par,s1⟩ : rayon.slice.Iter (Second × bald_pe_write_types.InputSectionRef))) mine fun _ => rfl
  refine Gives.step fun ⟨z,right_⟩ h7 => ?_
  have h7 := h7.symm.trans zipped
  obtain ⟨rfl,rfl⟩ := show z = ⟨⟨par,rows⟩,⟨par',s1⟩⟩ ∧ right_ = (·.a) by
    have same : (z,right_) = Adapts.adapted (rayon.slice.IterMut Row × rayon.slice.Iter (Second × bald_pe_write_types.InputSectionRef)) (⟨⟨par,rows⟩,⟨par',s1⟩⟩ : rayon.iter.zip.Zip (rayon.slice.IterMut Row) (rayon.slice.Iter (Second × bald_pe_write_types.InputSectionRef))) := by
      simpa using h7
    exact Prod.mk.inj (show (z,right_) = (⟨⟨par,rows⟩,⟨par',s1⟩⟩,(·.a)) from same)
  have both := ParLaws.gives_zip (left := rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT Row)
    (right := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Second × bald_pe_write_types.InputSectionRef)) mine (ParLaws.gives_iter par' s1)
  let after : List Row := (rows.val.zip s1.val).map fun p => (p.2.2,p.1.2)
  have al : after.length = rows.val.length := by simp [after,sv,(StableLists.perm _).length_eq]
  -- All have one output section and key, so only the input sections move.
  have av : after = StableLists.sorted (fun a b : Row => bySecond (g a.1) (g b.1)) rows.val := by
    refine List.ext_getElem (by rw [al,(StableLists.perm _).length_eq]) fun n h1 h2 => ?_
    have hn : n < rows.val.length := by omega
    have moved := (StableLists.perm (cmp := fun a b : Row => bySecond (g a.1) (g b.1)) rows.val).mem_iff.mp (List.getElem_mem h2)
    simp only [after,List.getElem_map,List.getElem_zip,sv]
    exact Prod.ext rfl (one _ (List.getElem_mem hn) _ moved)
  refine Gives.step fun z1 h8 => Gives.ret ?_
  have h8 := h8.symm.trans (ParLaws.for_each_ok (lends := inferInstance) (after := (⟨⟨par,.from after (by rw [al]; exact rows.property)⟩,⟨par',s1⟩⟩ : rayon.iter.zip.Zip (rayon.slice.IterMut Row) _)) () both
    (ParLaws.each_pure _ (fun p : Row × (Second × bald_pe_write_types.InputSectionRef) => ((p.2.2,p.1.2) : Row)) _ (by rintro ⟨⟨_,_,_⟩,⟨⟨_,_⟩,_⟩⟩ _; rfl)) (by
      change Std.bind (Lends.put _ _) _ = _
      simp only [Lends.put]
      rw [dite_eq_left al]
      exact bind_tc_ok _ _))
  obtain rfl := show z1 = _ by simpa using h8
  exact ⟨g,gv,by rw [← av]; simp⟩

/-! ### Groups of one output section and key -/

/-- If those that pass come first, their number says which they are. -/
theorem first_ones {α : Type} (P : α → Bool) : ∀ (l : List α), l.Pairwise (fun a b => P b = true → P a = true) → ∀ (i : Nat) (h : i < l.length), P l[i] = decide (i < l.countP P)
  | [], _, i, h => by simp at h
  | a :: l, order, i, h => by
    obtain ⟨one,rest⟩ := List.pairwise_cons.mp order
    rw [List.countP_cons]
    cases pa : P a with
    | false =>
      have none_ : ∀ b ∈ l, P b = false := fun b m => by
        cases pb : P b with
        | false => rfl
        | true => rw [one b m pb] at pa; cases pa
      rw [List.countP_eq_zero.mpr fun b m => by simp [none_ b m]]
      cases i with
      | zero => simp [pa]
      | succ i => simp [none_ _ (List.getElem_mem _)]
    | true =>
      cases i with
      | zero => simp [pa]
      | succ i => simpa using first_ones P l rest i (by simpa using h)

/-- A search in a sorted list finds what is there. -/
theorem search_ok (l : Slice Std.U64) (x : Std.U64) (sorted : l.val.Pairwise fun a b => a.val ≤ b.val) :
    Gives (core.slice.Slice.binary_search core.cmp.OrdU64 l x) fun r => (∃ i, r = .Ok i) ↔ x ∈ l.val := by
  have low := first_ones (fun y : Std.U64 => decide (y.val < x.val)) l.val (sorted.imp fun h => by simp only [decide_eq_true_eq]; omega)
  have high := first_ones (fun y : Std.U64 => decide (y.val ≤ x.val)) l.val (sorted.imp fun h => by simp only [decide_eq_true_eq]; omega)
  have le : l.val.countP (fun y => decide (y.val < x.val)) ≤ l.val.countP fun y => decide (y.val ≤ x.val) :=
    List.countP_mono_left fun y _ => by simp only [decide_eq_true_eq]; omega
  have run := core.slice.Slice.binary_search_by.eq (core.slice.Slice.binary_search.compare core.cmp.OrdU64) l x _ _ le List.countP_le_length fun i h => by
    have a := low i h
    have b := high i h
    simp only [decide_eq_decide] at a b
    change (do let c ← ok (compare l.val[i].val x.val); ok (c,x)) = _
    simp only [bind_tc_ok]
    split_ifs with c d
    · rw [Nat.compare_eq_lt.mpr (a.mpr c)]
    · rw [Nat.compare_eq_eq.mpr (by have := b.mpr d; have := mt a.mp c; omega)]
    · rw [Nat.compare_eq_gt.mpr (by have := mt b.mp d; omega)]
  intro r go
  obtain rfl := show _ = r by simpa using run.symm.trans go
  unfold core.slice.Slice.binary_search_by.answer
  split_ifs with some_
  · refine ⟨fun _ => ?_,fun _ => ⟨_,rfl⟩⟩
    have h : l.val.countP (fun y => decide (y.val < x.val)) < l.val.length := Nat.lt_of_lt_of_le some_ List.countP_le_length
    have a := low _ h
    have b := high _ h
    simp only [decide_eq_decide,Nat.lt_irrefl,iff_false] at a
    simp only [decide_eq_decide] at b
    have e : l.val[l.val.countP fun y => decide (y.val < x.val)] = x := UScalar.eq_of_val_eq (by have := b.mpr some_; omega)
    exact e ▸ List.getElem_mem h
  · refine ⟨fun ⟨_,no⟩ => (by cases no),fun m => ?_⟩
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
    have a := low i h
    have b := high i h
    simp only [decide_eq_decide,Nat.lt_irrefl,false_iff] at a
    simp only [decide_eq_decide,Nat.le_refl,true_iff] at b
    omega

open Classical in
/-- What sorts a section among those of its output section and key: its whole name if a section with that key has a longer name, and the rank of its object if there are ranks and
the key is of the import tables. -/
noncomputable def within (long : List Std.U64) (ranks : List Std.Usize) (named : bald_pe_write_types.InputSectionRef → List Std.U8) (a : Row) : Option (List Nat) × Nat :=
  (if a.2.2 ∈ long then some (bytes (PeNameOrder.whole a.2.2 (named a.1))) else none,
    if ranks ≠ [] ∧ grouped_import_key a.2.2 = ok true then (ranks[a.1.object.val]?.map (·.val)).getD 0 else 0)

/-- **Bald's order of sections:** by output section and key, whole name and import rank. -/
noncomputable def order (long : List Std.U64) (ranks : List Std.Usize) (named : bald_pe_write_types.InputSectionRef → List Std.U8) : Row → Row → Ordering :=
  compareLex byPlace (compareLex (compareOn fun a => (within long ranks named a).1) (compareOn fun a => (within long ranks named a).2))

instance (long ranks named) : Std.TransCmp (order long ranks named) := by unfold order; infer_instance

/-- Equal ones have one output section and key. -/
theorem place_eq (a b : Row) : byPlace a b = .eq ↔ a.2 = b.2 := by
  unfold byPlace
  rw [compareLex_eq_eq]
  simp only [compareOn,Nat.compare_eq_eq]
  constructor
  · rintro ⟨x,y⟩
    exact Prod.ext (UScalar.eq_of_val_eq x) (UScalar.eq_of_val_eq y)
  · intro h; rw [h]; exact ⟨rfl,rfl⟩

private theorem in_place {long ranks named} {a b : Row} (h : byPlace a b = .eq) : order long ranks named a b =
    compareLex (compareOn fun a => (within long ranks named a).1) (compareOn fun a => (within long ranks named a).2) a b := by
  unfold order
  rw [compareLex,h]; rfl

private theorem out_place {long ranks named} {a b : Row} (h : byPlace a b = .lt) : order long ranks named a b = .lt := by
  unfold order
  rw [compareLex,h]; rfl

private theorem same_place {b c : Row} (h : b.2 = c.2) (a : Row) : byPlace a b = byPlace a c := by
  simp only [byPlace,compareLex,compareOn,h]

theorem pair_same (p q : bald_pe_write_types.OutputSectionId × Std.U64) :
    core.tuple.PartialEqPair.eq bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId core.cmp.PartialEqU64 p q = ok (decide (p = q)) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change (do let same ← ok (decide (a = c)); if same then ok (decide (b = d)) else ok false) = _
  by_cases h : a = c <;> simp [h]

private theorem got_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem part_ok {α C : Type} {pred : core.ops.function.FnMut C α Bool} {s : Slice α} {c : C} {cut : Nat} (within : cut ≤ s.val.length)
    (tests : ∀ i (h : i < s.val.length), pred.call_mut c s.val[i] = ok (decide (i < cut),c)) : Gives (core.slice.Slice.partition_point pred s c) fun i => i.val = cut := by
  obtain ⟨n,run,nv⟩ := Straight.result (core.slice.Slice.partition_point.spec pred s c cut within tests)
  intro i go
  obtain rfl : i = n := by simpa using go.symm.trans run
  exact nv

theorem sort_groups_ok {F : Type} (fn : core.ops.function.Fn F bald_pe_write_types.InputSectionRef (Slice Std.U8)) (par : Par) (rows : Slice Row) (long : Slice Std.U64) (ranks : Slice Std.Usize) (f : F)
    (named : bald_pe_write_types.InputSectionRef → List Std.U8) (reads : ∀ a ∈ rows.val, ∃ s, fn.call f a.1 = ok s ∧ s.val = named a.1)
    (longs : long.val.Pairwise fun a b => a.val ≤ b.val) (sorted : rows.val.Pairwise fun a b => (byPlace a b).isLE = true) :
    Gives (sort_groups fn par rows long ranks f) fun r => r.val = StableLists.sorted (order long.val ranks.val named) rows.val := by
  let cmp := order long.val ranks.val named
  change Gives (sort_groups_loop fn par rows long ranks f 0#usize) _
  unfold sort_groups_loop
  refine Gives.loops (fun (x : Slice Row × Std.Usize) => x.2.val ≤ rows.val.length ∧ x.1.val = StableLists.sorted cmp (rows.val.take x.2.val) ++ rows.val.drop x.2.val ∧
    ∀ a ∈ rows.val.take x.2.val, ∀ b ∈ rows.val.drop x.2.val, byPlace a b = .lt) ?_ ⟨Nat.zero_le _,by simp [StableLists.sorted],by simp⟩
  rintro ⟨now,start⟩ ⟨inside,is,before⟩
  dsimp only at inside is before ⊢
  have size : now.val.length = rows.val.length := by rw [is]; simp [(StableLists.perm _).length_eq]; omega
  have done_ : (StableLists.sorted cmp (rows.val.take start.val)).length = start.val := by rw [(StableLists.perm _).length_eq]; simp [inside]
  have rest_ : now.val.drop start.val = rows.val.drop start.val := by rw [is]; exact List.drop_left' done_
  unfold sort_groups_loop.body
  dsimp only
  split
  case isFalse over =>
    have : start.val = rows.val.length := by have : ¬start.val < now.val.length := by simpa [Slice.len] using over
                                             omega
    refine Gives.ret ?_
    change now.val = _
    rw [is,this]; simp [cmp]
  rename_i more
  have more : start.val < rows.val.length := by have : start.val < now.val.length := by simpa [Slice.len] using more
                                                omega
  refine Gives.step fun head h1 => ?_
  obtain ⟨hl,hv⟩ : ∃ h : start.val < rows.val.length, rows.val[start.val] = head := by
    have := got_slice head h1
    have : (now.val.drop start.val)[0]? = some head := by simpa using this
    rw [rest_] at this
    exact List.getElem?_eq_some_iff.mp (by simpa using this)
  refine Gives.step fun first h2 => ?_
  obtain rfl : head.2 = first := by
    have : ok (head.2.1,head.2.2) = ok first := h2
    simpa using this
  refine Gives.step fun s h3 => ?_
  have sv : s.val = rows.val.drop start.val := by
    rw [← rest_]
    have h3 : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start } now = ok s := h3
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h3
    split at h3
    · obtain rfl : now.drop start = s := by simpa using h3
      simp
    · simp at h3
  let P : Row → Bool := fun b => decide (b.2 = head.2)
  have order_ : (rows.val.drop start.val).Pairwise fun a b => P b = true → P a = true := by
    have part := List.pairwise_iff_getElem.mp (sorted.sublist (List.drop_sublist start.val _))
    refine List.pairwise_iff_getElem.mpr fun i j hi hj ij pb => ?_
    have pb : (rows.val.drop start.val)[j].2 = head.2 := by simpa [P] using pb
    have least : (byPlace head (rows.val.drop start.val)[i]).isLE = true := by
      have zero : (rows.val.drop start.val)[0]'(by omega) = head := by simpa using hv
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · rw [zero,Std.ReflCmp.compare_self (cmp := byPlace)]; rfl
      · have := part 0 i (by omega) hi pos
        rwa [zero] at this
    have most := part i j hi hj ij
    rw [same_place pb] at most
    have := (place_eq _ _).mp (Std.OrientedCmp.isLE_antisymm (cmp := byPlace) most least)
    simpa [P] using this
  have pass := first_ones P s.val (sv ▸ order_)
  refine Gives.step fun i1 h4 => ?_
  have nv : i1.val = s.val.countP P := by
    refine part_ok List.countP_le_length (fun i h => ?_) i1 h4
    rw [← pass i h]
    change (do
      let p ← (ok (s.val[i].2.1,s.val[i].2.2) : Result (bald_pe_write_types.OutputSectionId × Std.U64))
      let b ← core.tuple.PartialEqPair.eq bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId core.cmp.PartialEqU64 p head.2
      ok (b,head.2)) = _
    simp only [bind_tc_ok,pair_same]
    rfl
  -- The group, and what comes behind it.
  have some_ : 0 < i1.val := by
    have zero : 0 < s.val.length := by rw [sv,List.length_drop]; omega
    have here := pass 0 zero
    have : P s.val[0] = true := by simp only [sv,List.getElem_drop,Nat.add_zero,hv]; simp [P]
    rw [this] at here
    rw [nv]; simpa using here.symm
  have most : start.val+i1.val ≤ rows.val.length := by
    have := List.countP_le_length (p := P) (l := s.val)
    rw [← nv,sv,List.length_drop] at this
    omega
  let group := (rows.val.drop start.val).take i1.val
  have cut : rows.val.take (start.val+i1.val) = rows.val.take start.val ++ group := List.take_add
  have one : ∀ a ∈ group, a.2 = head.2 := fun a m => by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    have hi' : i < i1.val ∧ i < s.val.length := by
      rw [sv]; simpa [group] using hi
    have := pass i hi'.2
    rw [← nv,decide_eq_true hi'.1] at this
    simp only [group,List.getElem_take]
    simpa [P,sv] using this
  have other : ∀ b ∈ rows.val.drop (start.val+i1.val), b.2 ≠ head.2 := fun b m => by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    have hi' : i1.val+i < s.val.length := by rw [sv]; simp only [List.length_drop] at hi ⊢; omega
    have := pass (i1.val+i) hi'
    rw [← nv,decide_eq_false (by omega)] at this
    simpa [P,sv,Nat.add_assoc] using this
  have between : ∀ a ∈ rows.val.take (start.val+i1.val), ∀ b ∈ rows.val.drop (start.val+i1.val), byPlace a b = .lt := fun a ma b mb => by
    rw [cut] at ma
    rcases List.mem_append.mp ma with ma | ma
    · refine before a ma b ?_
      rw [← List.drop_drop] at mb
      exact List.mem_of_mem_drop mb
    · have le : (byPlace a b).isLE = true := by
        have := sorted
        rw [← List.take_append_drop (start.val+i1.val) rows.val,List.pairwise_append] at this
        exact this.2.2 a (by rw [cut]; exact List.mem_append_right _ ma) b mb
      cases e : byPlace a b with
      | lt => rfl
      | eq => exact absurd ((place_eq _ _).mp e ▸ one a ma) (other b mb)
      | gt => rw [e] at le; cases le
  have joined : StableLists.sorted cmp (rows.val.take (start.val+i1.val)) = StableLists.sorted cmp (rows.val.take start.val) ++ StableLists.sorted cmp group := by
    rw [cut]
    refine StableLists.sorted_append fun a ma b mb => out_place (before a ma b ?_)
    exact List.mem_of_mem_take mb
  obtain ⟨z,add,add',zv⟩ := Straight.plusSize start i1 (by have := rows.property; omega)
  refine Gives.step fun last h5 => ?_
  obtain rfl : last = z := by simp_all [lift]
  -- What the group turns into, wherever it is sorted.
  have finish : ∀ out : List Row, out = StableLists.sorted cmp (rows.val.take start.val) ++ StableLists.sorted cmp group ++ rows.val.drop last.val →
      last.val ≤ rows.val.length ∧ out = StableLists.sorted cmp (rows.val.take last.val) ++ rows.val.drop last.val ∧
        ∀ a ∈ rows.val.take last.val, ∀ b ∈ rows.val.drop last.val, byPlace a b = .lt := fun out e =>
    ⟨by omega,by rw [e,zv,joined],by rw [zv]; exact between⟩
  refine Gives.step fun found h6 => Gives.step fun l h7 => Gives.step fun b h8 => Gives.step fun imports h9 => ?_
  have hl : l = true ↔ head.2.2 ∈ long.val := by
    have := search_ok long head.2.2 longs found h6
    dsimp only at this
    rw [← this]
    cases found with
    | Ok i => obtain rfl : true = l := by simpa [core.result.Result.is_ok] using h7
              simp
    | Err i => obtain rfl : false = l := by simpa [core.result.Result.is_ok] using h7
               simp
  have hi : imports = true ↔ ranks.val ≠ [] ∧ grouped_import_key head.2.2 = ok true := by
    have empty : b = true ↔ ranks.val = [] := by
      have : ok (decide (ranks.val.length = 0)) = ok b := by simpa [core.slice.Slice.is_empty] using h8
      obtain rfl := show decide (ranks.val.length = 0) = b by simpa using this
      simp
    cases b with
    | true =>
      obtain rfl : false = imports := by simpa using h9
      simp [empty.mp rfl]
    | false =>
      have h9 : grouped_import_key head.2.2 = ok imports := by simpa using h9
      rw [h9]
      simpa using fun _ => mt empty.mpr (by simp)
  -- What the sort of a group compares.
  have sorts : ∀ (g : bald_pe_write_types.InputSectionRef → Second), (∀ a ∈ group, sort_groups.closure_1.Insts.CoreOpsFunctionFnTupleInputSectionRefPairOptionShared4SliceU8Usize.call fn
      (l,head.2.2,f,imports,ranks) a.1 = ok (g a.1)) → StableLists.sorted (fun a b : Row => bySecond (g a.1) (g b.1)) group = StableLists.sorted cmp group := by
    intro g calls
    have is_ : ∀ a ∈ group, (g a.1).1.map (fun s => bytes s.val) = (within long.val ranks.val named a).1 ∧ (g a.1).2.val = (within long.val ranks.val named a).2 := fun a m => by
      have call := calls a m
      obtain ⟨text_,read,tv⟩ := reads a (List.mem_of_mem_drop (List.mem_of_mem_take m))
      obtain ⟨r,cuts,rv⟩ := PeNameOrder.beyond_ok head.2.2 text_
      unfold sort_groups.closure_1.Insts.CoreOpsFunctionFnTupleInputSectionRefPairOptionShared4SliceU8Usize.call at call
      obtain ⟨nm,h10,call⟩ := bound call
      have named_ : nm.map (fun s => bytes s.val) = (within long.val ranks.val named a).1 := by
        unfold within
        rw [one a m]
        cases l with
        | true =>
          rw [ite_eq_left (hl.mp rfl)]
          have h10 : (do let v ← (do let s ← fn.call f a.1; beyond head.2.2 s); ok (some v)) = ok nm := h10
          obtain ⟨v,h10,last_⟩ := bound h10
          obtain ⟨s',h11,h10⟩ := bound h10
          obtain rfl := ok_same (read.symm.trans h11)
          obtain rfl := ok_same (cuts.symm.trans h10)
          obtain rfl := ok_same last_
          simp [rv,tv]
        | false =>
          rw [ite_eq_right (mt hl.mpr (by simp))]
          obtain rfl := show none = nm by simpa [core.bool.Bool.then] using h10
          rfl
      unfold within at named_ ⊢
      rw [one a m] at named_ ⊢
      cases imports with
      | true =>
        rw [ite_eq_left (hi.mp rfl)]
        rw [ite_eq_left rfl] at call
        obtain ⟨oi,o1,call⟩ := bound call
        obtain rfl := ok_same (show ok a.1.object = ok oi from o1)
        obtain ⟨n1,o2,call⟩ := bound call
        obtain rfl := ok_same (show ok (UScalar.cast .Usize a.1.object) = ok n1 from o2)
        obtain ⟨i,h11,call⟩ := bound call
        have e := show (nm,i) = g a.1 by simpa using call
        rw [← e]
        refine ⟨named_,?_⟩
        have at_ : ranks.val[a.1.object.val]? = some i := by
          have := got_slice i h11
          simpa using this
        simp [at_]
      | false =>
        rw [ite_eq_right (mt hi.mpr (by simp))]
        have e := show (nm,0#usize) = g a.1 by simpa using call
        rw [← e]
        exact ⟨named_,rfl⟩
    refine ParLaws.mergeSort_congr _ _ _ fun a ma b mb => ?_
    rw [show cmp a b = _ from in_place ((place_eq a b).mpr ((one a ma).trans (one b mb).symm))]
    simp only [bySecond,compareLex,compareOn,(is_ a ma).1,(is_ a ma).2,(is_ b mb).1,(is_ b mb).2]
  have stores : ∀ (s1 : Slice Row) (back : Slice Row → Slice Row), core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start, «end» := last } now = ok (s1,back) →
      s1.val = group ∧ ∀ s2 : Slice Row, s2.val = StableLists.sorted cmp group →
        (back s2).val = StableLists.sorted cmp (rows.val.take start.val) ++ StableLists.sorted cmp group ++ rows.val.drop last.val := by
    intro s1 back h
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h
    split at h
    · have h := ok_same h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have grown : group.length = i1.val := by simp only [group,List.length_take,List.length_drop]; omega
      refine ⟨by simp only [Slice.from_val,List.slice,rest_,group]; congr 1; omega,fun s2 e => ?_⟩
      have long_ : s2.val.length = i1.val := by rw [e,(StableLists.perm _).length_eq,grown]
      have fits : min s2.val.length (now.val.length-start.val) = i1.val := by omega
      simp only [Slice.from_val,List.setSlice!,fits]
      have front : now.val.take start.val = StableLists.sorted cmp (rows.val.take start.val) := by rw [is]; exact List.take_left' done_
      have back_ : now.val.drop (start.val+i1.val) = rows.val.drop (start.val+i1.val) := by rw [← List.drop_drop,rest_,List.drop_drop]
      have all_ : s2.val.take i1.val = s2.val := List.take_of_length_le (by omega)
      rw [front,back_,all_,e,zv]
    · simp at h
  have sorted_ : Gives (do
      let (s1,back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Row) now { start, «end» := last }
      let s2 ← sort_group (sort_groups.closure_1.Insts.CoreOpsFunctionFnTupleInputSectionRefPairOptionShared4SliceU8Usize fn) par s1 (l,head.2.2,f,imports,ranks)
      ok (cont (back s2,last))) fun (r : ControlFlow (Slice Row × Std.Usize) (Slice Row)) => match r with
      | cont x => x.2.val ≤ rows.val.length ∧ x.1.val = StableLists.sorted cmp (rows.val.take x.2.val) ++ rows.val.drop x.2.val ∧
          ∀ a ∈ rows.val.take x.2.val, ∀ b ∈ rows.val.drop x.2.val, byPlace a b = .lt
      | done r => r.val = StableLists.sorted cmp rows.val := by
    refine Gives.step fun ⟨s1,back⟩ h10 => Gives.step fun s2 h11 => Gives.ret ?_
    obtain ⟨sv1,back_⟩ := stores s1 back h10
    obtain ⟨g,calls,is2⟩ := sort_group_ok _ par s1 _ (fun a ma b mb => by rw [sv1] at ma mb; rw [one a ma,one b mb]) s2 h11
    rw [sv1] at calls is2
    exact finish _ (back_ s2 (is2.trans (sorts g calls)))
  split
  · exact sorted_.imp fun r h => by cases r <;> exact h
  · split
    · exact sorted_.imp fun r h => by cases r <;> exact h
    · rename_i no_name no_rank
      refine Gives.ret (finish _ ?_)
      have alone : StableLists.sorted cmp group = group := by
        refine StableLists.sorted_same (List.pairwise_iff_forall_sublist.mpr fun {a b} sub => ?_)
        have ma := one a (sub.subset (by simp))
        have mb := one b (sub.subset (by simp))
        have : ∀ x : Row, x.2 = head.2 → within long.val ranks.val named x = (none,0) := fun x e => by
          unfold within
          rw [e,ite_eq_right (mt hl.mpr no_name),ite_eq_right (mt hi.mpr no_rank)]
        rw [show cmp a b = _ from in_place ((place_eq a b).mpr (ma.trans mb.symm))]
        simp [compareLex,compareOn,this a ma,this b mb]
      change now.val = _
      rw [alone,is,List.append_assoc]
      congr 1
      rw [zv,← List.drop_drop]
      exact (List.take_append_drop i1.val _).symm

private theorem settled_ok {α : Type} {Fits : α → Prop} {r : α} (h : settled Fits = ok r) : Fits r := by
  unfold settled at h
  split at h
  · rename_i some_
    obtain rfl := ok_same h
    exact some_.choose_spec
  · simp at h

/-- The order of output sections and keys. -/
def pairs (x y : bald_pe_write_types.OutputSectionId × Std.U64) : Ordering := compareLex (compareOn (·.1.val)) (compareOn (·.2.val)) x y

theorem pairs_ok (x y : bald_pe_write_types.OutputSectionId × Std.U64) :
    (Pair.Insts.CoreCmpOrd bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd core.cmp.OrdU64).cmp x y = ok (pairs x y) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change (do let o ← ok (compare a.val c.val); match o with | .eq => ok (compare b.val d.val) | o => ok o) = _
  simp only [bind_tc_ok,pairs,compareLex,compareOn]
  cases compare a.val c.val <;> rfl

instance : Std.TransCmp fun a b : Row => pairs a.2 b.2 := inferInstanceAs (Std.TransCmp byPlace)

/-- **Bald sorts sections stably** by their output sections and keys, then by whole names and import ranks. -/
theorem sort_names_ok {F : Type} (fn : core.ops.function.Fn F bald_pe_write_types.InputSectionRef (Slice Std.U8)) (par : Par) (rows : alloc.vec.Vec Row) (long : Slice Std.U64) (ranks : Slice Std.Usize)
    (f : F) (named : bald_pe_write_types.InputSectionRef → List Std.U8) (reads : ∀ a ∈ rows.val, ∃ s, fn.call f a.1 = ok s ∧ s.val = named a.1)
    (longs : long.val.Pairwise fun a b => a.val ≤ b.val) :
    Gives (sort_names fn par rows long ranks f) fun r => r.val = StableLists.sorted (order long.val ranks.val named) rows.val := by
  unfold sort_names
  refine Gives.step fun o h1 => Gives.step fun first h2 => ?_
  have firsts : first.val = StableLists.sorted byPlace rows.val := by
    cases o with
    | some v =>
      obtain rfl : v = first := by simpa [core.option.Option.unwrap_or_else] using h2
      have run : Par.sort_by_key _ _ par rows.deref _ = ok v.slice := settled_ok h1 v rfl
      have := StableLists.by_key (k := fun a : Row => a.2) (c := pairs) (fun _ _ => rfl) pairs_ok v.slice run
      rwa [show rows.deref.val = rows.val by simp [alloc.vec.Vec.deref]] at this
    | none =>
      obtain ⟨⟨s,back⟩,h3,h2⟩ := bound h2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_same h3)
      obtain ⟨s1,h4,h2⟩ := bound h2
      obtain rfl := ok_same h2
      exact StableLists.by_key (k := fun a : Row => a.2) (c := pairs) (fun _ _ => rfl) pairs_ok s1 h4
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut first)) fun ⟨s,back⟩ h3 => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_same h3)
  refine Gives.step fun s2 h4 => Gives.ret ?_
  have firsts : first.slice.val = StableLists.sorted byPlace rows.val := firsts
  have := sort_groups_ok fn par first.slice long ranks f named (fun a m => reads a ((StableLists.perm _).mem_iff.mp (firsts ▸ m))) longs (by rw [firsts]; exact StableLists.ordered _) s2 h4
  change s2.val = _
  rw [this,firsts]
  exact StableLists.sorted_again (fun a b h => (compareLex_eq_eq.mp h).1) _

/-- The key that Bald gives a section with this name: its first eight bytes, of which GNU mode replaces the first in `.CRT$`. -/
def Keyed (key : Std.U64) (text_ : List Std.U8) : Prop :=
  key.val = PeNameOrder.big (PeNameOrder.pad 8 text_) ∨ text_.take 5 = PeNameOrder.runtime ∧ key.val % 2^56 = PeNameOrder.big (PeNameOrder.pad 8 text_) % 2^56

private theorem even_same : ∀ {x y : List Std.U8}, x.length = y.length → PeNameOrder.even x y = .eq → x = y
  | [], [], _, _ => rfl
  | a :: x, b :: y, len, h => by
    have h : (compare a.val b.val).then (PeNameOrder.even x y) = .eq := h
    rw [Ordering.then_eq_eq] at h
    rw [UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h.1),even_same (by simpa using len) h.2]

/-- Names without zeros have the first bytes that their keys say. -/
private theorem pad_same : ∀ (n : Nat) {x y : List Std.U8}, 0#u8 ∉ x → 0#u8 ∉ y → PeNameOrder.pad n x = PeNameOrder.pad n y → x.take n = y.take n
  | 0, _, _, _, _, _ => by simp
  | n+1, [], [], _, _, _ => rfl
  | n+1, [], b :: y, _, hy, h => absurd (List.cons.inj h).1 (fun e => hy (by simp [e]))
  | n+1, a :: x, [], hx, _, h => absurd (List.cons.inj h).1.symm (fun e => hx (by simp [e]))
  | n+1, a :: x, b :: y, hx, hy, h => by
    obtain ⟨e,rest⟩ := List.cons.inj h
    rw [List.take_succ_cons,List.take_succ_cons,e,pad_same n (fun m => hx (by simp [m])) (fun m => hy (by simp [m])) rest]

private theorem text_same : ∀ x : List Std.U8, PeNameOrder.text x x = .eq
  | [] => rfl
  | a :: x => by rw [PeNameOrder.text_cons,text_same x,Nat.compare_eq_eq.mpr rfl]; rfl

private theorem text_longer : ∀ (x : List Std.U8) {y : List Std.U8}, y ≠ [] → PeNameOrder.text x (x++y) = .lt
  | [], y, h => by
    cases y with
    | nil => exact absurd rfl h
    | cons b y => simp [PeNameOrder.text,Nat.compare_eq_lt]
  | a :: x, y, h => by rw [List.cons_append,PeNameOrder.text_cons,text_longer x h,Nat.compare_eq_eq.mpr rfl]; rfl

private theorem whole_is {key : Std.U64} {n : List Std.U8} (h : Keyed key n) : PeNameOrder.whole key n = if 8 < n.length then n else [] := by
  unfold PeNameOrder.whole
  by_cases long : 8 < n.length
  · rw [ite_eq_left long,ite_eq_left ⟨long,h.elim (fun e => .inl e.symm) fun e => .inr ⟨e.1,e.2.symm⟩⟩]
  · rw [ite_eq_right long,ite_eq_right fun e => long e.1]

/-- **Names are in the order of their bytes,** if their keys have the same first byte in place of another. `long` has the keys of names with more than eight bytes. -/
theorem names_ordered {long : List Std.U64} {ranks : List Std.Usize} {named : bald_pe_write_types.InputSectionRef → List Std.U8} {a b : Row}
    (same : a.2.1 = b.2.1) (ka : Keyed a.2.2 (named a.1)) (kb : Keyed b.2.2 (named b.1))
    (group : a.2.2.val / 2^56 = b.2.2.val / 2^56 ∧ PeNameOrder.big (PeNameOrder.pad 8 (named a.1)) / 2^56 = PeNameOrder.big (PeNameOrder.pad 8 (named b.1)) / 2^56)
    (longs : 8 < (named a.1).length ∨ 8 < (named b.1).length → a.2.2 = b.2.2 → a.2.2 ∈ long) (za : 0#u8 ∉ named a.1) (zb : 0#u8 ∉ named b.1)
    (h : (order long ranks named a b).isLE = true) : (compare (bytes (named a.1)) (bytes (named b.1))).isLE = true := by
  have low : ∀ {k : Std.U64} {n}, Keyed k n → k.val % 2^56 = PeNameOrder.big (PeNameOrder.pad 8 n) % 2^56 := fun h => h.elim (fun e => by rw [e]) (·.2)
  have la := low ka
  have lb := low kb
  have keys : compare a.2.2.val b.2.2.val = PeNameOrder.even (PeNameOrder.pad 8 (named a.1)) (PeNameOrder.pad 8 (named b.1)) := by
    rw [← PeNameOrder.compare_big _ _ (by simp [PeNameOrder.pad_length])]
    rcases Nat.lt_trichotomy a.2.2.val b.2.2.val with c | c | c
    · rw [Nat.compare_eq_lt.mpr c]; exact (Nat.compare_eq_lt.mpr (by omega)).symm
    · rw [Nat.compare_eq_eq.mpr c]; exact (Nat.compare_eq_eq.mpr (by omega)).symm
    · rw [Nat.compare_eq_gt.mpr c]; exact (Nat.compare_eq_gt.mpr (by omega)).symm
  rw [← text_is]
  have place : byPlace a b = compare a.2.2.val b.2.2.val := by simp [byPlace,compareLex,compareOn,same]
  cases e : compare a.2.2.val b.2.2.val with
  | lt =>
    rcases PeNameOrder.first_bytes 8 (named a.1) (named b.1) with f | f
    · rw [← keys,e] at f; cases f
    · rw [← f,← keys,e]; rfl
  | gt =>
    have : order long ranks named a b = .gt := by unfold order; rw [compareLex,place,e]; rfl
    rw [this] at h; cases h
  | eq =>
    have key : a.2.2 = b.2.2 := UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp e)
    have front := pad_same 8 za zb (even_same (by simp [PeNameOrder.pad_length]) (keys.symm.trans e))
    rw [in_place ((place_eq a b).mpr (Prod.ext same key))] at h
    have names_ : a.2.2 ∈ long → (compare (bytes (if 8 < (named a.1).length then named a.1 else [])) (bytes (if 8 < (named b.1).length then named b.1 else []))).isLE = true := fun m => by
      have h := h
      simp only [compareLex,compareOn,within,key ▸ m,m,ite_true,whole_is ka,whole_is kb] at h
      revert h
      change ((compare (bytes _) (bytes _)).then _).isLE = true → _
      cases compare (bytes (if 8 < (named a.1).length then named a.1 else [])) (bytes (if 8 < (named b.1).length then named b.1 else [])) <;> simp
    by_cases la : 8 < (named a.1).length <;> by_cases lb : 8 < (named b.1).length
    · have := names_ (longs (.inl la) key)
      rwa [ite_eq_left la,ite_eq_left lb,← text_is] at this
    · have := names_ (longs (.inl la) key)
      rw [ite_eq_left la,ite_eq_right lb] at this
      cases n : named a.1 with
      | nil => rw [n] at la; simp at la
      | cons c cs => rw [n] at this; cases this
    · rw [List.take_of_length_le (by omega)] at front
      have cut := List.take_append_drop 8 (named b.1)
      rw [← front] at cut
      rw [← cut,text_longer _ (by intro none_; have := congrArg List.length none_; simp at this; omega)]; rfl
    · rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at front
      rw [front,text_same]; rfl

#print axioms sort_group_ok
#print axioms sort_groups_ok
#print axioms sort_names_ok
#print axioms names_ordered
end PeNameSort
