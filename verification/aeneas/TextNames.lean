import LayoutBinOrdering
import ParLaws
import Straight

/-! `sort_by_name` orders inputs by a key of their section's name. It keeps every input, and equal keys keep the order of offsets, files and
sections. The list for `.text` that it gets has all inputs of the section (`GnuTextSort`). -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_ordering
open core.iter.traits.iterator (Iterator)
open bald_par (each)
namespace TextNames
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

abbrev Id := bald_input_types.InputSectionId
abbrev Entry := Std.U64 × Id

/-- The place of an input in the order of offsets, files and sections. -/
def place (x : Entry) : Nat := (x.1.val * 2^32 + (show Std.U32 from x.2.file).val) * 2^32 + (show Std.U32 from x.2.section).val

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

variable {K : Type} (c : K → K → Ordering)

private theorem swaps [Std.TransCmp c] (a b : K) (p q : Nat) : (c a b).then (compare p q) = ((c b a).then (compare q p)).swap := by
  rw [Std.OrientedCmp.eq_swap (cmp := c) (a := a),Std.OrientedCmp.eq_swap (cmp := compare) (a := p)]
  cases c b a <;> cases compare q p <;> rfl

private theorem chains [Std.TransCmp c] (x y z : K) (p q r : Nat) (h : (c x y).then (compare p q) ≠ .gt) (k : (c y z).then (compare q r) ≠ .gt) :
    (c x z).then (compare p r) ≠ .gt := by
  have a := Std.TransCmp.isLE_trans (cmp := c) (a := x) (b := y) (c := z)
  have b := Std.TransCmp.isLE_trans (cmp := c) (a := y) (b := z) (c := x)
  have e := Std.TransCmp.isLE_trans (cmp := c) (a := z) (b := x) (c := y)
  rw [Std.OrientedCmp.eq_swap (cmp := c) (a := z) (b := x),Std.OrientedCmp.eq_swap (cmp := c) (a := y) (b := x)] at b
  rw [Std.OrientedCmp.eq_swap (cmp := c) (a := z) (b := x),Std.OrientedCmp.eq_swap (cmp := c) (a := z) (b := y)] at e
  have n : ∀ p q : Nat, compare p q ≠ .gt ↔ p ≤ q := fun p q => by
    rw [ne_eq,Nat.compare_eq_gt]; omega
  generalize c x y = u at *
  generalize c y z = v at *
  generalize c x z = w at *
  cases u <;> cases v <;> cases w <;> first
    | exact absurd (a rfl rfl) (by decide)
    | exact absurd (b rfl rfl) (by decide)
    | exact absurd (e rfl rfl) (by decide)
    | exact absurd rfl h
    | exact absurd rfl k
    | exact (n p r).mpr (((n p q).mp h).trans ((n q r).mp k))
    | exact fun no => nomatch no

/-- By key, then by place. -/
def order (x y : K × Entry) : Ordering := (c x.1 y.1).then (compare (place x.2) (place y.2))

private theorem laws [Std.TransCmp c] : (∀ x y, order c x y = (order c y x).swap) ∧
    ∀ x y z, order c x y ≠ .gt → order c y z ≠ .gt → order c x z ≠ .gt :=
  ⟨fun _ _ => swaps c _ _ _ _,fun _ _ _ => chains c _ _ _ _ _ _⟩

/-- What the comparison of the rows returns, if `K` has a total order `c`. -/
private theorem compared {ord : core.cmp.Ord K} (is : ∀ a b, ord.cmp a b = ok (c a b)) (x y : K × Entry) :
    (TupleVUT.Insts.CoreCmpOrd ord core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd).cmp x y = ok (order c x y) := by
  obtain ⟨k,a,f,s⟩ := x
  obtain ⟨l,b,g,t⟩ := y
  change Std.U32 at f s g t
  have small (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
  have wide (x y : Std.U64) : liftFun2 core.cmp.impls.OrdU64.cmp x y = ok (compare x.val y.val) := rfl
  unfold order place
  rw [lex _ _ _ _ (2^32) (by scalar_tac) (by scalar_tac),lex _ _ _ _ (2^32) (by scalar_tac) (by scalar_tac)]
  show core.tuple.OrdTriple.cmp _ _ _ (k,a,(⟨f,s⟩ : Id)) (l,b,(⟨g,t⟩ : Id)) = _
  unfold core.tuple.OrdTriple.cmp core.tuple.OrdPair.cmp
  simp only [is,wide,bind_ok,bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp,
    bald_input_types.FileId.Insts.CoreCmpOrd.cmp,bald_input_types.SectionId.Insts.CoreCmpOrd.cmp,small]
  cases c k l <;> cases compare a.val b.val <;> cases compare f.val g.val <;> simp

private theorem ordered [Std.TransCmp c] {ord : core.cmp.Ord K} (is : ∀ a b, ord.cmp a b = ok (c a b)) (keyed : List (K × Entry)) :
    bald_par.sort.Order (TupleVUT.Insts.CoreCmpOrd ord core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd).cmp
      keyed fun x y => decide (order c x y = .lt) := by
  obtain ⟨swap,trans⟩ := laws c
  have flip : ∀ x y, order c y x ≠ .lt ↔ order c x y ≠ .gt := fun x y => by rw [swap x y]; cases order c y x <;> decide
  refine ⟨fun x _ y _ => ⟨_,compared c is x y,by simp⟩,fun x _ y _ h => ?_,fun x _ y _ z _ h k => ?_⟩
  · simp only [decide_eq_true_eq,decide_eq_false_iff_not] at h ⊢
    rw [swap y x,h]; decide
  · simp only [decide_eq_false_iff_not] at h k ⊢
    exact (flip x z).mpr (trans x y z ((flip x y).mp h) ((flip y z).mp k))

private theorem same_ok {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem first {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The key of an input: `key` of the name in its header. -/
def keyOf {T : Type} (inst : core.ops.function.Fn T (Slice Std.U8) K) (files : Slice bald_input_types.ObjectFile) (key : T) (i : Id) : Result K := do
  let f ← Slice.index_usize files (UScalar.cast .Usize (show Std.U32 from i.file))
  let h ← Slice.index_usize f.sections (UScalar.cast .Usize (show Std.U32 from i.section))
  let called ← bald_input_types.ObjectFile.section_name f h
  inst.call key called

private theorem gathered {T : Type} (ord : core.cmp.Ord K) (inst : core.ops.function.Fn T (Slice Std.U8) K) (files : Slice bald_input_types.ObjectFile) (key : T) :
    ∀ (xs : List Entry) (ys : List (K × Entry)),
      each (gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call ord inst (files,key)) xs = ok ys →
      ys.map Prod.snd = xs ∧ ∀ y ∈ ys, keyOf inst files key y.2.2 = ok y.1
  | [], ys, run => by
    simp only [each,ok.injEq] at run
    subst run
    exact ⟨rfl,fun _ h => by cases h⟩
  | x :: xs, ys, run => by
    simp only [each] at run
    obtain ⟨y,one,run⟩ := first run
    obtain ⟨zs,more,run⟩ := first run
    cases (by simpa using run : _ = ys)
    obtain ⟨same,all⟩ := gathered ord inst files key xs zs more
    obtain ⟨o,i⟩ := x
    simp only [gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call,uncurry,
      bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,
      bald_input_types.SectionId.index,bind_ok] at one
    obtain ⟨f,atf,one⟩ := first one
    obtain ⟨h,ath,one⟩ := first one
    obtain ⟨called,read,one⟩ := first one
    obtain ⟨k,keyed,one⟩ := first one
    cases (by simpa using one : _ = y)
    have is : keyOf inst files key i = ok k := by
      have atf : files.index_usize (UScalar.cast .Usize (show Std.U32 from i.file)) = ok f := atf
      have ath : f.sections.index_usize (UScalar.cast .Usize (show Std.U32 from i.section)) = ok h := ath
      simp only [keyOf,atf,bind_ok,ath,read,keyed]
    refine ⟨by simp [same],fun y my => ?_⟩
    rcases List.mem_cons.mp my with rfl | my
    · exact is
    · exact all y my

/-- **`sort_by_name` returns the same inputs**, by key, and inputs with one key by offset, file and section. -/
theorem names_exact [Std.TransCmp c] {T : Type} {ord : core.cmp.Ord K} (is : ∀ a b, ord.cmp a b = ok (c a b))
    {inst : core.ops.function.Fn T (Slice Std.U8) K} {par : bald_par.Par} {files : Slice bald_input_types.ObjectFile}
    {list out : alloc.vec.Vec Entry} {key : T} (run : gnu_text.sort_by_name ord inst par files list key = ok out) :
    out.val.Perm list.val ∧ ∃ keyed : List (K × Entry), keyed.map Prod.snd = out.val ∧ (∀ y ∈ keyed, keyOf inst files key y.2.2 = ok y.1) ∧
      keyed.Pairwise fun x y => order c x y ≠ .gt := by
  unfold gnu_text.sort_by_name at run
  simp only [rayon.iter.ParallelIterator.map.default,bind_ok] at run
  obtain ⟨it,start,run⟩ := first run
  have start : ok (⟨par,list.slice⟩ : rayon.slice.Iter Entry) = ok it := start
  cases (by simpa using start : _ = it)
  obtain ⟨keyed,made,run⟩ := first run
  obtain ⟨same,keys⟩ := gathered ord inst files key _ _ (ParLaws.collect_map (ParLaws.gives_iter par list.slice) _ _ made)
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut] at run
  obtain ⟨sorted,ran,run⟩ := first run
  have ordered := ordered c is (ord := ord) keyed.slice.val
  obtain ⟨out',done_,perm,rising⟩ := ParLaws.unstable_ok ordered
  cases (by simpa using ran.symm.trans done_ : sorted = out')
  simp only [alloc.vec.Vec.clear,core.iter.traits.iterator.Iterator.map.default,bind_ok] at run
  obtain ⟨ii,into,run⟩ := first run
  have into : ok (⟨sorted⟩ : alloc.vec.into_iter.IntoIter (K × Entry)) = ok ii := into
  obtain rfl := same_ok into
  have yields := (Iterator.Yields.ofVec (⟨sorted⟩ : alloc.vec.Vec (K × Entry))).map
    (gnu_text.sort_by_name.closure_1.Insts.CoreOpsFunctionFnMutTupleTupleKU64InputSectionIdPairU64InputSectionId ord inst) () Prod.snd fun _ _ => rfl
  have same : keyed.slice.val.map Prod.snd = list.val := same
  have moved := alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket _) (alloc.vec.Vec.from ([] : List Entry) (Nat.zero_le _)) _ rfl yields (by simp)
  have result := run.symm.trans moved
  obtain rfl := same_ok result
  refine ⟨?_,sorted.val,?_,fun y my => keys y (perm.subset my),rising.imp fun {x y} h => ?_⟩
  · rw [alloc.vec.Vec.from_val]
    exact same ▸ perm.map Prod.snd
  · rw [alloc.vec.Vec.from_val]; rfl
  · rw [decide_eq_false_iff_not] at h
    rw [(laws c).1 x y]
    revert h
    cases order c y x <;> simp

/-- It ends if each input has a header, and its name a key. `g` gives the keys. -/
theorem names_end [Std.TransCmp c] {T : Type} {ord : core.cmp.Ord K} (is : ∀ a b, ord.cmp a b = ok (c a b))
    {inst : core.ops.function.Fn T (Slice Std.U8) K} {par : bald_par.Par} {files : Slice bald_input_types.ObjectFile} {list : alloc.vec.Vec Entry} {key : T}
    {g : Entry → K} (gives : ∀ x ∈ list.val,
      gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call ord inst (files,key) x = ok (g x,x)) :
    ∃ out, gnu_text.sort_by_name ord inst par files list key = ok out := by
  have items := ParLaws.gives_map (gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId ord inst) (files,key)
    (ParLaws.gives_iter par list.slice) (ParLaws.each_pure _ (fun x => (g x,x)) list.slice.val gives)
  obtain ⟨keyed,made,same⟩ := ParLaws.collect_ok items (by simp)
  obtain ⟨sorted,ran,perm,-⟩ := ParLaws.unstable_ok (s := keyed.slice) (ordered c is keyed.slice.val)
  have ran : bald_par.Par.sort_unstable (TupleVUT.Insts.CoreCmpOrd ord core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd) par
    (alloc.vec.Vec.deref_mut keyed).1 = ok sorted := ran
  have yields := (Iterator.Yields.ofVec (⟨sorted⟩ : alloc.vec.Vec (K × Entry))).map
    (gnu_text.sort_by_name.closure_1.Insts.CoreOpsFunctionFnMutTupleTupleKU64InputSectionIdPairU64InputSectionId ord inst) () Prod.snd fun _ _ => rfl
  have moved := alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket _) (alloc.vec.Vec.from ([] : List Entry) (Nat.zero_le _)) _ rfl yields (by simp)
  refine ⟨_,Eq.trans ?_ moved⟩
  unfold gnu_text.sort_by_name
  refine (Straight.pass (x := (⟨par,list.slice⟩ : rayon.slice.Iter Entry)) rfl _).trans ?_
  simp only [rayon.iter.ParallelIterator.map.default,bind_ok]
  refine (Straight.pass made _).trans ?_
  simp only [lift,bind_ok,uncurry]
  refine (Straight.pass ran _).trans ?_
  simp only [alloc.vec.Vec.clear,core.iter.traits.iterator.Iterator.map.default,bind_ok]
  exact (Straight.pass (x := (⟨sorted⟩ : alloc.vec.into_iter.IntoIter (K × Entry))) rfl _).trans rfl

#print axioms names_exact
#print axioms names_end
end TextNames
