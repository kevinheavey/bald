import LayoutBinOrder
import ParLaws
import Straight

/-! GNU mode sorts `.text` by the group of each input's name. The list that it sorts has every input of the output section once, with
the offset that the binners gave it, and starts in the order of these offsets. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
open core.iter.traits.iterator (Iterator)
namespace GnuTextSort
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false

abbrev Id := bald_input_types.InputSectionId
abbrev Row := bald_layout_placement.Placement

def small (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def wide (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

theorem small_val {n : Nat} (h : n < 2^32) : (small n).val = n := by
  show (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem wide_val {n : Nat} (h : n ≤ Std.Usize.max) : (wide n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  have := Std.Usize.max
  scalar_tac

/-- The row is one of this output section. -/
def Hosts (output : Std.U32) (p : Row) : Bool := decide (2 < p.out_sec.val ∧ output.val + p.out_sec.val = 2^32 - 1)

/-- The inputs of one file in the output section. -/
def mine (output : Std.U32) (file : Nat) (rows : List Row) : List (Std.U64 × Id) :=
  ((rows.zipIdx).filter fun e => Hosts output e.1).map fun e => (e.1.offset,⟨small file,small e.2⟩)

/-- `enumerate` numbers what the iterator yields. -/
theorem numbered {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) : ∀ c : Nat, c + xs.length ≤ Std.Usize.max →
    (core.iter.traits.iterator.IteratorEnumerate it).Yields ⟨i,wide c⟩ ((xs.zipIdx c).map fun e => (wide e.2,e.1)) := by
  induction h with
  | @nil s t stop =>
    intro c _
    exact .nil (t := ⟨t,wide c⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop])
  | @cons s t x xs step _ ih =>
    intro c room
    simp only [List.length_cons] at room
    have cv := wide_val (n := c) (by omega)
    obtain ⟨z,add,wadd,zv⟩ := Straight.plusSize (wide c) 1#usize (by rw [cv]; scalar_tac)
    have z_ : z = wide (c+1) := UScalar.eq_of_val_eq (by rw [zv,cv,wide_val (by omega)]; rfl)
    rw [List.zipIdx_cons,List.map_cons]
    refine .cons (t := ⟨t,wide (c+1)⟩) ?_ (ih (c+1) (by omega))
    rw [← z_]
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]

/-- A row leads to its output section. -/
theorem hosts (output : Std.U32) (p : Row) : ∃ r, bald_layout_placement.PlacementTarget.output_section p.out_sec = ok r ∧
    (r = some output ↔ Hosts output p = true) := by
  obtain ⟨t,o⟩ := p
  change Std.U32 at t
  unfold bald_layout_placement.PlacementTarget.output_section bald_layout_placement.PlacementTarget.MERGE Hosts
  have flip : (~~~t).val = 2^32 - 1 - t.val := by
    change (~~~t.bv).toNat = _
    rw [BitVec.toNat_not]
    rfl
  have bound := t.hBounds
  by_cases h : t > 2#u32
  · refine ⟨some (~~~t),by simp [h,lift,bald_layout_merge_types.OutputSectionId.from_u32],?_⟩
    have low : 2 < t.val := by scalar_tac
    simp only [Option.some.injEq,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨low,by rw [flip]; scalar_tac⟩
    · rintro ⟨_,e⟩
      exact UScalar.eq_of_val_eq (by rw [flip]; omega)
  · refine ⟨none,by simp [h],?_⟩
    have : ¬ 2 < t.val := by scalar_tac
    simp [this]

private theorem ids {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    bald_input_types.InputSectionId.from_usize_unchecked (wide a) (wide b) = ok ⟨small a,small b⟩ := by
  have one (n : Nat) (h : n < 2^32) : (wide n).val ≤ U32.rMax ∧
      (UScalar.cast .U32 (wide n) : Std.U32) = small n := by
    have v := wide_val (n := n) (by scalar_tac)
    refine ⟨by rw [v]; simp only [U32.rMax]; omega,UScalar.eq_of_val_eq ?_⟩
    rw [small_val h,UScalar.cast_val_eq,v]; exact Nat.mod_eq_of_lt h
  obtain ⟨la,ca⟩ := one a ha
  obtain ⟨lb,cb⟩ := one b hb
  unfold bald_input_types.InputSectionId.from_usize_unchecked bald_input_types.FileId.from_usize_unchecked
    bald_input_types.SectionId.from_usize_unchecked bald_input_types.InputSectionId.new
  simp [lift,massert,la,lb,ca,cb]

/-- What one worker returns for a file. -/
theorem file_exact (output : Std.U32) {file : Nat} (few : file < 2^32) (rows : Slice Row) (short : rows.val.length < 2^32) :
    ∃ v, inputs_of.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Mut4SlicePlacementVecPairU64InputSectionId.call output
      (wide file,rows) = ok v ∧ v.val = mine output file rows.val := by
  have room : rows.val.length ≤ Std.Usize.max := rows.property
  have all := numbered (Iterator.Yields.ofSlice rows 0) 0 (by simp)
  rw [List.drop_zero] at all
  have kept := all.filter inputs_of.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairUsizeShared6PlacementBool output
    (fun e => Hosts output e.2) fun ⟨n,p⟩ _ => by
      obtain ⟨r,run,is⟩ := hosts output p
      change inputs_of.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairUsizeShared6PlacementBool.call_mut output (n,p) = _
      unfold inputs_of.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairUsizeShared6PlacementBool.call_mut
      simp only [uncurry,run,bind_ok]
      have same : core.option.PartialEqOption.eq bald_layout_merge_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId r (some output) =
          ok (Hosts output p) := by
        cases r with
        | none => simp only [reduceCtorEq,false_iff,Bool.not_eq_true] at is; simp [core.option.PartialEqOption.eq,is]
        | some o =>
          simp only [core.option.PartialEqOption.eq,bald_layout_merge_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq,ok.injEq]
          rw [Bool.eq_iff_iff,decide_eq_true_eq,← is,Option.some.injEq]
      rw [same,bind_ok]
  have made := kept.map inputs_of.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared6PlacementPairU64InputSectionId
    (wide file) (fun e => (e.2.offset,(⟨small file,small e.1.val⟩ : Id))) fun e me => by
      obtain ⟨⟨p,n⟩,mn,rfl⟩ := List.mem_map.mp (List.mem_filter.mp me).1
      have low : n < rows.val.length := by simpa using (List.mem_zipIdx mn).2.1
      change inputs_of.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared6PlacementPairU64InputSectionId.call_mut (wide file) (wide n,p) = _
      unfold inputs_of.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared6PlacementPairU64InputSectionId.call_mut
      simp only [uncurry,ids few (show n < 2^32 by omega),bind_ok,wide_val (show n ≤ Std.Usize.max by omega)]
  obtain ⟨v,run,is⟩ := made.collect (by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp))
  refine ⟨v,?_,is.trans ?_⟩
  · unfold inputs_of.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Mut4SlicePlacementVecPairU64InputSectionId.call
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
      core.iter.traits.iterator.Iterator.filter.default,core.iter.traits.iterator.Iterator.map.default,bind_ok]
    exact run
  unfold mine
  rw [List.filter_map,List.map_map]
  refine List.map_congr_left fun e me => ?_
  have low : e.2 < rows.val.length := by simpa using (List.mem_zipIdx (List.mem_filter.mp me).1).2.1
  simp only [Function.comp_apply,wide_val (show e.2 ≤ Std.Usize.max by omega)]

#print axioms file_exact
/-- All inputs of the output section, file by file. -/
def held (output : Std.U32) (rows : List (Slice Row)) : List (Std.U64 × Id) := rows.zipIdx.flatMap fun e => mine output e.2 e.1.val

private theorem files_exact (output : Std.U32) : ∀ (rows : List (Slice Row)) (k : Nat) (ys : List (Std.Usize × Slice Row)),
    (∀ r ∈ rows, r.val.length < 2^32) → k + rows.length < 2^32 → ys.map (·.2) = rows → ys.map (·.1.val) = List.range' k rows.length →
    ∃ vs, bald_par.each (inputs_of.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Mut4SlicePlacementVecPairU64InputSectionId.call output) ys = ok vs ∧
      vs.flatMap (·.val) = (rows.zipIdx k).flatMap fun e => mine output e.2 e.1.val
  | [], k, ys, _, _, items, _ => by
    obtain rfl : ys = [] := List.map_eq_nil_iff.mp items
    exact ⟨[],rfl,rfl⟩
  | r :: rows, k, ys, short, few, items, places => by
    cases ys with
    | nil => cases items
    | cons y ys =>
      obtain ⟨n,q⟩ := y
      simp only [List.map_cons,List.cons.injEq,List.length_cons,List.range'_succ] at items places few
      obtain ⟨rfl,items⟩ := items
      obtain ⟨at_,places⟩ := places
      obtain ⟨vs,rest,is⟩ := files_exact output rows (k+1) ys (fun r m => short r (by simp [m])) (by omega) items places
      obtain ⟨v,run,one⟩ := file_exact output (file := k) (by omega) q (short q (by simp))
      have num : n = wide k := UScalar.eq_of_val_eq (by rw [at_,wide_val (by scalar_tac)])
      refine ⟨v :: vs,by rw [num]; simp only [bald_par.each,run,rest,bind_ok],?_⟩
      rw [List.flatMap_cons,is,one,List.zipIdx_cons,List.flatMap_cons]

/-- The place of an input in the order of offsets, files and sections. -/
def key (x : Std.U64 × Id) : Nat := (x.1.val * 2^32 + (show Std.U32 from x.2.file).val) * 2^32 + (show Std.U32 from x.2.section).val

private theorem lex (a b c d m : Nat) (hc : c < m) (hd : d < m) :
    compare (a * m + c) (b * m + d) = (compare a b).then (compare c d) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by nlinarith [Nat.mul_le_mul_right m h])]; rfl
  · subst h; rw [Nat.compare_eq_eq.mpr rfl]
    rcases Nat.lt_trichotomy c d with h | h | h
    · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]; rfl
    · subst h; simp
    · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by nlinarith [Nat.mul_le_mul_right m h])]; rfl

private theorem compared (x y : Std.U64 × Id) : (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd).cmp x y =
    ok (compare (key x) (key y)) := by
  obtain ⟨a,f,s⟩ := x
  obtain ⟨b,g,t⟩ := y
  change Std.U32 at f s g t
  have order (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
  have order' (x y : Std.U64) : liftFun2 core.cmp.impls.OrdU64.cmp x y = ok (compare x.val y.val) := rfl
  unfold key
  rw [lex _ _ _ _ (2^32) (by scalar_tac) (by scalar_tac),lex _ _ _ _ (2^32) (by scalar_tac) (by scalar_tac)]
  show core.tuple.OrdPair.cmp _ _ (a,(⟨f,s⟩ : Id)) (b,(⟨g,t⟩ : Id)) = _
  unfold core.tuple.OrdPair.cmp
  simp only [order',bind_ok,bald_input_types.InputSectionId.Insts.CoreCmpOrd,bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp,
    bald_input_types.FileId.Insts.CoreCmpOrd.cmp,bald_input_types.SectionId.Insts.CoreCmpOrd.cmp,order]
  cases compare a.val b.val <;> cases compare f.val g.val <;> simp

private theorem first {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- **The list has the inputs of the output section with their offsets**, each as often as `held` has it, in ascending order. -/
theorem inputs_exact {par : bald_par.Par} {rows : Slice (Slice Row)} {output : Std.U32} {list : alloc.vec.Vec (Std.U64 × Id)}
    (short : ∀ r ∈ rows.val, r.val.length < 2^32) (few : rows.val.length < 2^32) (run : inputs_of par rows output = ok list) :
    list.val.Perm (held output rows.val) ∧ list.val.Pairwise fun x y => key x ≤ key y := by
  unfold inputs_of at run
  simp only [rayon.iter.IndexedParallelIterator.enumerate.default,rayon.iter.ParallelIterator.map.default,bind_ok] at run
  obtain ⟨it,start,run⟩ := first run
  have start : ok (⟨par,rows⟩ : rayon.slice.Iter (Slice Row)) = ok it := start
  cases (by simpa using start : _ = it)
  obtain ⟨placed,made,run⟩ := first run
  obtain ⟨ys,count,items,places⟩ := ParLaws.numbered_ok rows.val 0 (by have := rows.property; omega)
  have each_ := ParLaws.collect_map (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Row))
    (i := ⟨par,rows⟩) (ParLaws.gives_iter par rows) count) _ _ made
  obtain ⟨vs,ran,flat⟩ := files_exact output rows.val 0 ys short (by omega) items places
  have same : vs = placed.val := by
    have := ran.symm.trans each_
    simpa using this
  subst same
  obtain ⟨whole,joined,run⟩ := first run
  have whole_ := ParLaws.vec_val joined
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut] at run
  obtain ⟨sorted,ran',run⟩ := first run
  obtain ⟨out,done_,perm,order⟩ := ParLaws.unstable_ok (s := whole.slice) (ParLaws.order_nat key fun x _ y _ => compared x y)
  cases (by simpa using ran'.symm.trans done_ : sorted = out)
  cases (by simpa using run : _ = list)
  refine ⟨perm.trans (by rw [show whole.slice.val = whole.val from rfl,whole_,flat]; exact .refl _),order.imp fun h => by simpa using h⟩

/-- `inputs_of` ends. -/
theorem inputs_end (par : bald_par.Par) {rows : Slice (Slice Row)} (output : Std.U32) (short : ∀ r ∈ rows.val, r.val.length < 2^32) (few : rows.val.length < 2^32)
    (room : (held output rows.val).length ≤ Std.Usize.max) : ∃ list, inputs_of par rows output = ok list := by
  obtain ⟨ys,count,items,places⟩ := ParLaws.numbered_ok rows.val 0 (by have := rows.property; omega)
  obtain ⟨vs,ran,flat⟩ := files_exact output rows.val 0 ys short (by omega) items places
  have same : ys.length = rows.val.length := by rw [← items,List.length_map]
  have many : vs.length = ys.length := by
    have : ∀ {α β : Type} {f : α → Result β} {xs : List α} {zs : List β}, bald_par.each f xs = ok zs → zs.length = xs.length := by
      intro α β f xs
      induction xs with
      | nil => intro zs run; simp only [bald_par.each,ok.injEq] at run; simp [← run]
      | cons x xs ih =>
        intro zs run
        simp only [bald_par.each] at run
        obtain ⟨y,_,run⟩ := first run
        obtain ⟨more,rest,run⟩ := first run
        cases (by simpa using run : _ = zs)
        simp [ih rest]
    exact this ran
  have gives := ParLaws.gives_map (inst := rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Row)))
    inputs_of.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Mut4SlicePlacementVecPairU64InputSectionId output
    (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Row))
      (i := ⟨par,rows⟩) (ParLaws.gives_iter par rows) count) ran
  obtain ⟨placed,made,rfl⟩ := ParLaws.collect_ok gives (by rw [many,same]; exact rows.property)
  obtain ⟨list,joined,-⟩ := ParLaws.vec_ok (xs := placed.val.flatMap (·.val)) (by rw [flat]; exact room)
  have joined : bald_parallel_write.par_flatten par placed = ok list := joined
  obtain ⟨out,sorted,-⟩ := ParLaws.unstable_ok (s := list.slice) (ParLaws.order_nat key fun x _ y _ => compared x y)
  have sorted : bald_par.Par.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd) par (alloc.vec.Vec.deref_mut list).1 = ok out := sorted
  refine ⟨(alloc.vec.Vec.deref_mut list).2 out,?_⟩
  unfold inputs_of
  refine (Straight.pass (x := (⟨par,rows⟩ : rayon.slice.Iter (Slice Row))) rfl _).trans ?_
  simp only [rayon.iter.IndexedParallelIterator.enumerate.default,rayon.iter.ParallelIterator.map.default,bind_ok]
  refine (Straight.pass made _).trans ?_
  simp only [joined,bind_ok,lift,uncurry]
  exact (Straight.pass sorted _).trans rfl

/-- An input is in the list exactly if its row is one of the output section, and then with the offset of the row. -/
theorem held_iff (output : Std.U32) {rows : List (Slice Row)} {x : Std.U64} {i : Id} : (x,i) ∈ held output rows ↔
    ∃ (file sec : Nat) (r : Slice Row) (p : Row), rows[file]? = some r ∧ r.val[sec]? = some p ∧ Hosts output p = true ∧
      x = p.offset ∧ i = ⟨small file,small sec⟩ := by
  simp only [held,mine,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.exists,List.mem_zipIdx_iff_getElem?,Prod.mk.injEq]
  constructor
  · rintro ⟨r,file,at_,p,sec,⟨here,yes⟩,rfl,rfl⟩
    exact ⟨file,sec,r,p,at_,here,yes,rfl,rfl⟩
  · rintro ⟨file,sec,r,p,at_,here,yes,rfl,rfl⟩
    exact ⟨r,file,at_,p,sec,⟨here,yes⟩,rfl,rfl⟩

private theorem small_inj {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) (h : small a = small b) : a = b := by
  rw [← small_val ha,← small_val hb,h]

/-- **It has each input once.** -/
theorem held_once (output : Std.U32) {rows : List (Slice Row)} (short : ∀ r ∈ rows, r.val.length < 2^32) (few : rows.length < 2^32) :
    ((held output rows).map Prod.snd).Nodup := by
  have numbers {α : Type} (l : List α) : l.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
    have : (l.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact List.pairwise_map.mp this
  unfold held
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun e me => ?_,(numbers rows).imp_of_mem ?_⟩
  · obtain ⟨r,file⟩ := e
    have there := List.mem_zipIdx_iff_getElem?.mp me
    unfold mine
    rw [List.map_map]
    refine List.pairwise_map.mpr (((numbers r.val).filter _).imp_of_mem ?_)
    intro a b ma mb ne same
    have low {e : Row × Nat} (m : e ∈ r.val.zipIdx) : e.2 < 2^32 :=
      ((List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp m)).1).trans (short r (List.mem_of_getElem? there))
    exact ne (small_inj (low (List.mem_filter.mp ma).1) (low (List.mem_filter.mp mb).1) (congrArg (·.section) same))
  · intro a b ma mb ne
    have low {e : Slice Row × Nat} (m : e ∈ rows.zipIdx) : e.2 < 2^32 :=
      ((List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp m)).1).trans few
    show List.Disjoint _ _
    intro i one two
    simp only [mine,List.map_map,List.mem_map,Function.comp_apply] at one two
    obtain ⟨_,_,rfl⟩ := one
    obtain ⟨_,_,same⟩ := two
    exact ne (small_inj (low ma) (low mb) (congrArg (·.file) same).symm)

#print axioms inputs_exact
#print axioms inputs_end
#print axioms held_iff
#print axioms held_once
end GnuTextSort
