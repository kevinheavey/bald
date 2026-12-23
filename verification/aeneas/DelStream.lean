import Straight
import DelMath
import DelTable
import LayoutPlacement

/-! Offsets mapped one after another. The walk remembers where the last one was, and gives what a fresh lookup gives. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_placement DelMath DelTable
namespace DelStream
set_option linter.unusedSimpArgs false

/-- The base-register change at an offset. -/
def Kind (s : SortedRebases) (off : Nat) : Option RebaseKind := (s.val.find? fun e => e.1.val = off).map Prod.snd
def before (s : SortedRebases) (off : Nat) : Nat := s.val.countP fun e => e.1.val < off

/-- What the walk knows: the ranges that end by the last offset, their length, and sites before it. -/
structure Follows (r : SectionRemapper) : Prop where
  good : Good r.section
  next : r.next.val ≤ finished (ranges r.section.dels) r.previous.val
  removed : r.removed.val = total ((ranges r.section.dels).take r.next.val)
  sites : r.rebase_next.val ≤ before r.section.rebase r.previous.val

theorem remapper_exact (t : SectionDels) (good : Good t) : ∃ r, SectionDels.remapper t = ok r ∧ Follows r ∧ r.section = t :=
  ⟨_,rfl,⟨good,Nat.zero_le _,by simp [total],Nat.zero_le _⟩,rfl⟩

theorem finished_mono (l : Ranges) {a b : Nat} (h : a ≤ b) : finished l a ≤ finished l b :=
  List.countP_mono_left fun r _ e => by simp only [decide_eq_true_iff] at e ⊢; omega
theorem before_mono (s : SortedRebases) {a b : Nat} (h : a ≤ b) : before s a ≤ before s b :=
  List.countP_mono_left fun r _ e => by simp only [decide_eq_true_iff] at e ⊢; omega

theorem before_iff {s : SortedRebases} (order : s.val.Pairwise fun a b => a.1.val < b.1.val) (off i : Nat) (x : i < s.val.length) :
    s.val[i].1.val < off ↔ i < before s off := by
  have := (boundary (fun e : Std.U32 × RebaseKind => decide (e.1.val < off)) s.val
    (order.imp fun {a b} h e => by simp only [decide_eq_true_iff] at e ⊢; omega)).1 i x
  exact decide_eq_decide.mp this

theorem finished_le (d : Pairs) (off : Nat) : finished (ranges d) off ≤ d.val.length := by
  rw [← ranges_length]; exact List.countP_le_length

theorem stop (r : Std.U32 × Std.U32) : ∃ v : Std.U64, UScalar.cast .U64 r.1 + UScalar.cast .U64 r.2 = ok v ∧
    Std.U64.wrapping_add (UScalar.cast .U64 r.1) (UScalar.cast .U64 r.2) = v ∧ v.val = r.1.val + r.2.val := by
  have := small r.1
  have := small r.2
  obtain ⟨v,add,wadd,vv⟩ := Straight.plus64 (UScalar.cast .U64 r.1) (UScalar.cast .U64 r.2) (by rw [cast_,cast_]; scalar_tac)
  rw [cast_,cast_] at vv
  exact ⟨v,add,wadd,vv⟩

/-- Stepping over ranges reaches the first that ends after `off`. -/
theorem steps (t : SectionDels) (good : Good t) (off : Std.U64) (i : Std.Usize) (sum : Std.U64)
    (le : i.val ≤ finished (ranges t.dels) off.val) (is : sum.val = total ((ranges t.dels).take i.val)) :
    ∃ i' sum', SectionRemapper.remap_loop t.dels i sum off = ok (i',sum') ∧ i'.val = finished (ranges t.dels) off.val ∧
      sum'.val = total ((ranges t.dels).take i'.val) := by
  have top := finished_le t.dels off.val
  have room := good.room
  have len := ranges_length t.dels
  generalize left : finished (ranges t.dels) off.val - i.val = n
  induction n generalizing i sum with
  | zero =>
    refine ⟨i,sum,?_,by omega,is⟩
    have body : SectionRemapper.remap_loop.body t.dels off i sum = ok (done (i,sum)) := by
      unfold SectionRemapper.remap_loop.body
      by_cases h : i.val < t.dels.val.length
      · obtain ⟨v,add,wadd,vv⟩ := stop t.dels.val[i.val]
        have after := mt (finished_iff good.proper.1 off.val i.val (by omega)).mp (by omega)
        rw [ranges_get _ _ h] at after
        have after : ¬ t.dels.val[i.val].1.val + t.dels.val[i.val].2.val ≤ off.val := after
        have c : v > off := by change off.val < v.val; omega
        simp only [get_,bind_ok,List.getElem?_eq_getElem h,uncurry,lift,add,wadd,c,ite_true]
      · simp only [get_,bind_ok,List.getElem?_eq_none (show t.dels.val.length ≤ i.val by omega)]
    rw [SectionRemapper.remap_loop,loop.eq_1]
    simp only [body,uncurry,bind_ok]
  | succ n ih =>
    have h : i.val < t.dels.val.length := by omega
    have here := (finished_iff good.proper.1 off.val i.val (by omega)).mpr (by omega)
    have next := step (ranges t.dels) i.val (by omega)
    have low := below good.proper.1 off.val (i.val + 1) (by omega)
    rw [ranges_get _ _ h] at here next
    have here : t.dels.val[i.val].1.val + t.dels.val[i.val].2.val ≤ off.val := here
    have next : _ = _ + t.dels.val[i.val].2.val := next
    obtain ⟨v,add,wadd,vv⟩ := stop t.dels.val[i.val]
    have c : ¬ v > off := by change ¬ off.val < v.val; omega
    obtain ⟨sum1,add1,wadd1,v1⟩ := Straight.plus64 sum (UScalar.cast .U64 t.dels.val[i.val].2) (by rw [cast_]; scalar_tac)
    rw [cast_] at v1
    obtain ⟨i1,add2,wadd2,v2⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    have v2 : i1.val = i.val + 1 := v2
    obtain ⟨i',sum',run,rest⟩ := ih i1 sum1 (by omega) (by rw [v2,next]; omega) (by omega)
    refine ⟨i',sum',?_,rest⟩
    have body : SectionRemapper.remap_loop.body t.dels off i sum = ok (cont (i1,sum1)) := by
      unfold SectionRemapper.remap_loop.body
      simp only [get_,bind_ok,List.getElem?_eq_getElem h,uncurry,lift,add,wadd,c,ite_false,add1,wadd1,add2,wadd2]
    rw [← run,SectionRemapper.remap_loop,loop.eq_1]
    simp only [body,uncurry,bind_ok]
    rfl

theorem ends1 (off : Std.U64) (e : Std.U32 × Std.U32) :
    SectionRemapper.remap.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut off e = ok (decide (e.1.val + e.2.val ≤ off.val),off) := by
  obtain ⟨v,add,wadd,vv⟩ := stop e
  rw [SectionRemapper.remap.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut,← vv]
  simp only [uncurry,lift,bind_ok,add,wadd]
  rfl

theorem ends3 (off : Std.U64) (e : Std.U32 × Std.U32) :
    SectionRemapper.remap.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut off e = ok (decide (e.1.val + e.2.val ≤ off.val),off) := by
  obtain ⟨v,add,wadd,vv⟩ := stop e
  rw [SectionRemapper.remap.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut,← vv]
  simp only [uncurry,lift,bind_ok,add,wadd]
  rfl

/-- Whichever way it gets there, forwards, far forwards or back, an offset loses the ranges that end by it. -/
theorem remap_exact (r : SectionRemapper) (f : Follows r) (off : Std.U64) :
    ∃ v r', SectionRemapper.remap r off = ok (v,r') ∧ v.val + removed (ranges r.section.dels) off.val = off.val ∧
      Follows r' ∧ r'.section = r.section ∧ r'.next.val = finished (ranges r.section.dels) off.val ∧ r'.previous = off := by
  obtain ⟨good,next,rem,sites⟩ := f
  have top := finished_le r.section.dels off.val
  have room := good.room
  have low := below good.proper.1 off.val _ (Nat.le_refl _)
  have all := removed_eq good.proper.1 off.val
  -- Any way that finds the count of finished ranges and their length is right.
  have finish (i : Std.Usize) (s : Std.U64) (k : Std.Usize) (iv : i.val = finished (ranges r.section.dels) off.val)
      (sv : s.val = total ((ranges r.section.dels).take i.val)) (kv : k.val ≤ before r.section.rebase off.val) :
      ∃ v : Std.U64, off - s = ok v ∧ Std.U64.wrapping_sub off s = v ∧ v.val + removed (ranges r.section.dels) off.val = off.val ∧
        Follows ⟨r.section,i,s,off,k⟩ := by
    obtain ⟨v,sub,wsub,vv⟩ := Straight.minus64 off s (by rw [sv,iv]; exact low)
    exact ⟨v,sub,wsub,by rw [all,vv,sv,iv]; omega,good,Nat.le_of_eq iv,sv,kv⟩
  unfold SectionRemapper.remap
  by_cases back : off.val < r.previous.val
  · rw [ite_eq_left (show off < r.previous from back)]
    have sites_le : before r.section.rebase off.val ≤ r.section.rebase.val.length := List.countP_le_length
    obtain ⟨k,find,kv⟩ := Straight.result (core.slice.Slice.partition_point.spec
      SectionRemapper.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairU32RebaseKindBool (alloc.vec.Vec.deref r.section.rebase) off
      (before r.section.rebase off.val) (by rw [deref_val]; exact sites_le) (fun i h => by
        have h' : i < r.section.rebase.val.length := by rw [deref_val] at h; exact h
        simp only [deref_val]
        refine (Straight.pass (x := UScalar.cast .U64 r.section.rebase.val[i].1) rfl _).trans ?_
        refine congrArg (fun b => ok (b,off)) (decide_eq_decide.mpr ?_)
        refine Iff.trans ?_ (before_iff good.sites off.val i h')
        change (UScalar.cast .U64 _).val < _ ↔ _
        rw [cast_]))
    obtain ⟨i,find',iv⟩ := ended r.section off good _
      SectionRemapper.remap.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool off (ends1 off)
    obtain ⟨c,get,cv⟩ := sum_at r.section good i (by omega)
    obtain ⟨v,sub,wsub,vv,f⟩ := finish i (UScalar.cast .U64 c) k iv (by rw [cast_,cv]) (Nat.le_of_eq kv)
    refine ⟨v,_,?_,vv,f,rfl,iv,rfl⟩
    simp only [find,find',get,lift,bind_ok,sub,wsub]
  rw [ite_eq_right (show ¬ off < r.previous from back)]
  have more := finished_mono (ranges r.section.dels) (Nat.le_of_not_lt back)
  have sites' := Nat.le_trans sites (before_mono r.section.rebase (Nat.le_of_not_lt back))
  have eight : GALLOP.val = 8 := by simp [GALLOP]
  obtain ⟨i,add,wadd,iv⟩ := Straight.plusSize r.next GALLOP (by rw [eight]; omega)
  rw [eight] at iv
  obtain ⟨b,test,bv⟩ : ∃ b, core.option.Option.is_some_and
      SectionRemapper.remap.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2PairU32U32Bool r.section.dels.val[i.val]? off = ok b ∧
      (b = true ↔ i.val < finished (ranges r.section.dels) off.val) := by
    by_cases h : i.val < r.section.dels.val.length
    · obtain ⟨v,add,wadd,vv⟩ := stop r.section.dels.val[i.val]
      refine ⟨decide (v ≤ off),?_,?_⟩
      · simp only [List.getElem?_eq_getElem h,core.option.Option.is_some_and,
          SectionRemapper.remap.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2PairU32U32Bool.call_once,uncurry,lift,bind_ok,add,wadd]
      · rw [decide_eq_true_iff,← finished_iff good.proper.1 off.val i.val (by rwa [ranges_length]),ranges_get _ _ h]
        change v.val ≤ _ ↔ _
        rw [vv]; rfl
    · exact ⟨false,by simp only [List.getElem?_eq_none (Nat.le_of_not_lt h),core.option.Option.is_some_and],by simp; omega⟩
  simp only [get_,add,wadd,lift,bind_ok,test]
  cases b with
  | true =>
    have far := bv.mp rfl
    obtain ⟨i1,add1,wadd1,v1⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    have v1 : i1.val = r.next.val + 9 := by have : i1.val = i.val + 1 := v1; omega
    obtain ⟨rest,cut,rv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := Std.U32 × Std.U32)
      ⟨i1⟩ r.section.dels.slice (by change i1.val ≤ r.section.dels.val.length; omega))
    have rv : rest.val = r.section.dels.val.drop (r.next.val + 9) := by rw [← v1]; exact rv
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.U32 × Std.U32)) r.section.dels ⟨i1⟩ = ok rest := by
      unfold alloc.vec.Vec.index; exact cut
    obtain ⟨i2,add2,wadd2,v2⟩ := Straight.plusSize GALLOP 1#usize (by rw [eight]; change 8 + 1 ≤ _; scalar_tac)
    have v2 : i2.val = 9 := by rw [v2,eight]; rfl
    obtain ⟨i3,find,v3⟩ := Straight.result (core.slice.Slice.partition_point.spec
      SectionRemapper.remap.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool rest off
      (finished (ranges r.section.dels) off.val - (r.next.val + 9)) (by rw [rv,List.length_drop]; omega) (fun j h => by
        have h' : r.next.val + 9 + j < r.section.dels.val.length := by rw [rv,List.length_drop] at h; omega
        have item : rest.val[j] = r.section.dels.val[r.next.val + 9 + j] := by simp only [rv,List.getElem_drop]
        rw [item]
        refine (ends3 off _).trans (congrArg (fun b => ok (b,off)) (decide_eq_decide.mpr ?_))
        have := finished_iff good.proper.1 off.val _ (by rwa [ranges_length])
        rw [ranges_get _ _ h'] at this
        have this : r.section.dels.val[r.next.val + 9 + j].1.val + r.section.dels.val[r.next.val + 9 + j].2.val ≤ off.val ↔ _ := this
        exact this.trans (by omega)))
    obtain ⟨i4,add4,wadd4,v4⟩ := Straight.plusSize i2 i3 (by omega)
    obtain ⟨i5,add5,wadd5,v5⟩ := Straight.plusSize r.next i4 (by omega)
    have iv5 : i5.val = finished (ranges r.section.dels) off.val := by omega
    obtain ⟨c,get,cv⟩ := sum_at r.section good i5 (by omega)
    obtain ⟨v,sub,wsub,vv,f⟩ := finish i5 (UScalar.cast .U64 c) r.rebase_next iv5 (by rw [cast_,cv]) sites'
    refine ⟨v,_,?_,vv,f,rfl,iv5,rfl⟩
    simp only [ite_true,add1,wadd1,lift,bind_ok,cut,add2,wadd2,find,add4,wadd4,add5,wadd5,get,sub,wsub]
  | false =>
    obtain ⟨i1,s1,run,iv1,sv1⟩ := steps r.section good off r.next r.removed (Nat.le_trans next more) rem
    obtain ⟨v,sub,wsub,vv,f⟩ := finish i1 s1 r.rebase_next iv1 sv1 sites'
    refine ⟨v,_,?_,vv,f,rfl,iv1,rfl⟩
    simp only [Bool.false_eq_true,ite_false,run,uncurry,lift,bind_ok,sub,wsub]

/-- Whether a range starts at `off`. -/
def Starts (l : Ranges) (off : Nat) : Prop := ∃ e ∈ l, e.1 = off

/-- A range that starts at `off` is the first unfinished one, or an empty one just before it. -/
theorem starts_near {l : Ranges} (apart : Apart l) (off : Nat) : Starts l off ↔
    (∃ x : finished l off < l.length, l[finished l off].1 = off) ∨
    ∃ k, ∃ x : k < l.length, finished l off = k + 1 ∧ l[k].1 = off := by
  constructor
  · rintro ⟨e,m,rfl⟩
    obtain ⟨i,x,rfl⟩ := List.mem_iff_getElem.mp m
    have edge := finished_iff apart l[i].1
    rcases Nat.lt_or_ge i (finished l l[i].1) with lt | ge
    · -- It is empty. Whatever finishes after it starts there too.
      have len : finished l l[i].1 ≤ l.length := List.countP_le_length
      refine .inr ⟨finished l l[i].1 - 1,by omega,by omega,?_⟩
      have last := (edge (finished l l[i].1 - 1) (by omega)).mpr (by omega)
      rcases Nat.lt_or_eq_of_le (show i ≤ finished l l[i].1 - 1 by omega) with lt | e
      · have := order apart i _ (by omega) lt
        omega
      · simp only [← e]
    · have full := mt (edge i x).mp (by omega)
      rcases Nat.lt_or_eq_of_le ge with lt | e
      · have := mt (edge _ (by omega)).mp (Nat.lt_irrefl _)
        have := order apart _ i x lt
        omega
      · exact .inl ⟨by omega,by simp only [e]⟩
  · rintro (⟨x,e⟩ | ⟨k,x,_,e⟩)
    · exact ⟨_,List.getElem_mem x,e⟩
    · exact ⟨_,List.getElem_mem x,e⟩

theorem starts_test (d : Pairs) (i : Nat) (off : Std.U64) : ∃ b, core.option.Option.is_some_and
    SectionRemapper.remap_deleted.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PairU32U32Bool d.val[i]? off = ok b ∧
    (b = true ↔ ∃ x : i < (ranges d).length, (ranges d)[i].1 = off.val) := by
  by_cases h : i < d.val.length
  · refine ⟨decide (core.convert.num.FromU64U32.from d.val[i].1 = off),?_,?_⟩
    · simp only [List.getElem?_eq_getElem h,core.option.Option.is_some_and,
        SectionRemapper.remap_deleted.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PairU32U32Bool.call_once,
        SectionRemapper.remap_deleted.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut,
        SectionRemapper.remap_deleted.closure.Insts.CoreOpsFunctionFnTupleShared3PairU32U32Bool.call,uncurry,lift,bind_ok]
    · rw [decide_eq_true_iff]
      have x : i < (ranges d).length := by rwa [ranges_length]
      have eq : core.convert.num.FromU64U32.from d.val[i].1 = off ↔ d.val[i].1.val = off.val :=
        ⟨fun e => by rw [← e,wide],fun e => UScalar.eq_of_val_eq (by rw [wide,e])⟩
      rw [eq]
      constructor
      · exact fun e => ⟨x,by rw [ranges_get _ _ h]; exact e⟩
      · rintro ⟨_,e⟩; rw [ranges_get _ _ h] at e; exact e
  · exact ⟨false,by rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl,
      fun h => by simp at h,fun ⟨x,_⟩ => by rw [ranges_length] at x; exact absurd x h⟩

theorem remap_deleted_exact (r : SectionRemapper) (f : Follows r) (off : Std.U64) :
    ∃ v b r', SectionRemapper.remap_deleted r off = ok ((v,b),r') ∧ v.val + removed (ranges r.section.dels) off.val = off.val ∧
      (b = true ↔ Starts (ranges r.section.dels) off.val) ∧ Follows r' ∧ r'.section = r.section ∧ r'.previous = off := by
  obtain ⟨v,r',run,vv,f',same,at_next,at_off⟩ := remap_exact r f off
  obtain ⟨b,test,bv⟩ := starts_test r.section.dels r'.next.val off
  have near := starts_near f.good.proper.1 off.val
  rw [at_next] at bv
  unfold SectionRemapper.remap_deleted
  simp only [run,uncurry,bind_ok,same,get_,test]
  cases b with
  | true => exact ⟨v,true,r',rfl,vv,by rw [near]; exact ⟨fun _ => .inl (bv.mp rfl),fun _ => rfl⟩,f',same,at_off⟩
  | false =>
    obtain ⟨b,test,cv⟩ := starts_test r.section.dels (core.num.Usize.wrapping_sub r'.next 1#usize).val off
    refine ⟨v,b,r',by simp only [Bool.false_eq_true,ite_false,lift,bind_ok,test],vv,?_,f',same,at_off⟩
    have no : ¬ ∃ x : finished (ranges r.section.dels) off.val < (ranges r.section.dels).length,
        (ranges r.section.dels)[finished (ranges r.section.dels) off.val].1 = off.val := fun h => by have := bv.mpr h; simp at this
    rw [near,cv]
    have len := ranges_length r.section.dels
    have room := f.good.room
    have w : (core.num.Usize.wrapping_sub r'.next 1#usize).val = if r'.next.val = 0 then Std.Usize.max else r'.next.val - 1 := by
      have top : r'.next.val ≤ Std.Usize.max := by scalar_tac
      have size : UScalar.size .Usize = Std.Usize.max + 1 := by
        have : Std.Usize.size = Std.Usize.max + 1 := by scalar_tac
        rw [← this]; simp [UScalar.size,Std.Usize.size,Std.Usize.numBits]
      have pos : 0 < Std.Usize.max := by scalar_tac
      refine (Std.Usize.wrapping_sub_val_eq r'.next 1#usize).trans ?_
      rw [size,show (1#usize : Std.Usize).val = 1 from rfl]
      split
      · rename_i z; rw [z]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
      · rw [show r'.next.val + (Std.Usize.max + 1 - 1) = (r'.next.val - 1) + (Std.Usize.max + 1) by omega,Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [at_next] at w
    refine Iff.trans ?_ (or_iff_right no).symm
    constructor
    · rintro ⟨x,e⟩
      split at w
      · omega
      · exact ⟨_,x,by omega,e⟩
    · rintro ⟨k,x,is,e⟩
      rw [ite_eq_right (by omega)] at w
      have w : (core.num.Usize.wrapping_sub r'.next 1#usize).val = k := by omega
      simp only [w]
      exact ⟨x,e⟩

theorem kind_at {s : SortedRebases} (order : s.val.Pairwise fun a b => a.1.val < b.1.val) (off : Nat) :
    Kind s off = if h : before s off < s.val.length then (if s.val[before s off].1.val = off then some s.val[before s off].2 else none) else none := by
  have edge := before_iff order off
  have none_ (no : ∀ i (x : i < s.val.length), s.val[i].1.val ≠ off) : Kind s off = none := by
    unfold Kind
    rw [List.find?_eq_none.mpr]; · rfl
    intro e m
    obtain ⟨i,x,rfl⟩ := List.mem_iff_getElem.mp m
    simpa using no i x
  have sorted (i j : Nat) (y : j < s.val.length) (lt : i < j) := List.pairwise_iff_getElem.mp order i j (by omega) y lt
  by_cases h : before s off < s.val.length
  · rw [dite_eq_left h]
    have here := mt (edge _ h).mp (Nat.lt_irrefl _)
    by_cases c : s.val[before s off].1.val = off
    · rw [ite_eq_left c]
      unfold Kind
      have : (s.val.find? fun e => e.1.val = off) = some s.val[before s off] := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp [c],_,h,rfl,fun j lt => ?_⟩
        have := sorted j _ h lt
        simp; omega
      rw [this]; rfl
    · rw [ite_eq_right c]
      refine none_ fun i x e => ?_
      have := mt (edge i x).mpr (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt this) with lt | same
      · have := sorted _ i x lt; omega
      · simp only [← same] at e; exact c e
  · rw [dite_eq_right h]
    refine none_ fun i x e => ?_
    have := (edge i x).mpr (by omega)
    omega

theorem sites_walk (r : SectionRemapper) (good : Good r.section) (off : Std.U64)
    (le : r.rebase_next.val ≤ before r.section.rebase off.val) :
    ∃ i, SectionRemapper.relocation_loop r off = ok (Kind r.section.rebase off.val,r.section.dels,r.section.rebase,r.section.cum,r.next,r.removed,r.previous,i) ∧
      i.val = before r.section.rebase off.val := by
  have room := good.room'
  have top : before r.section.rebase off.val ≤ r.section.rebase.val.length := List.countP_le_length
  have edge := before_iff good.sites off.val
  generalize left : before r.section.rebase off.val - r.rebase_next.val = n
  induction n generalizing r with
  | zero =>
    have here : r.rebase_next.val = before r.section.rebase off.val := by omega
    refine ⟨r.rebase_next,?_,here⟩
    have body : SectionRemapper.relocation_loop.body r off =
        ok (done (Kind r.section.rebase off.val,r.section.dels,r.section.rebase,r.section.cum,r.next,r.removed,r.previous,r.rebase_next)) := by
      unfold SectionRemapper.relocation_loop.body
      rw [kind_at good.sites]
      by_cases h : before r.section.rebase off.val < r.section.rebase.val.length
      · have after := mt (edge _ h).mp (Nat.lt_irrefl _)
        have c : core.convert.num.FromU64U32.from r.section.rebase.val[before r.section.rebase off.val].1 ≥ off := by
          change off.val ≤ (core.convert.num.FromU64U32.from _).val; rw [wide]; omega
        have eq (x : Std.U32) : (core.convert.num.FromU64U32.from x = off) = (x.val = off.val) :=
          propext ⟨fun e => by rw [← e,wide],fun e => UScalar.eq_of_val_eq (by rw [wide,e])⟩
        simp only [get_,here,bind_ok,List.getElem?_eq_getElem h,uncurry,lift,c,ite_true,core.bool.Bool.then_some,dite_eq_left h,eq,decide_eq_true_iff]
      · simp only [get_,here,bind_ok,List.getElem?_eq_none (Nat.le_of_not_lt h),dite_eq_right h]
    rw [SectionRemapper.relocation_loop,loop.eq_1]
    simp only [body,uncurry,bind_ok]
  | succ n ih =>
    have h : r.rebase_next.val < r.section.rebase.val.length := by omega
    have less := (edge _ h).mpr (by omega)
    have c : ¬ core.convert.num.FromU64U32.from r.section.rebase.val[r.rebase_next.val].1 ≥ off := by
      change ¬ off.val ≤ (core.convert.num.FromU64U32.from _).val; rw [wide]; omega
    obtain ⟨k,add,wadd,kv⟩ := Straight.plusSize r.rebase_next 1#usize (by change _ + 1 ≤ _; omega)
    have kv : k.val = r.rebase_next.val + 1 := kv
    obtain ⟨i,run,iv⟩ := ih { r with rebase_next := k } good
      (show k.val ≤ before r.section.rebase off.val by omega) room top edge (show before r.section.rebase off.val - k.val = n by omega)
    refine ⟨i,?_,iv⟩
    have body : SectionRemapper.relocation_loop.body r off = ok (cont ({ r with rebase_next := k },off)) := by
      unfold SectionRemapper.relocation_loop.body
      simp only [get_,bind_ok,List.getElem?_eq_getElem h,uncurry,lift,c,ite_false,add,wadd]
    refine Eq.trans ?_ run
    rw [SectionRemapper.relocation_loop,loop.eq_1]
    simp only [body,uncurry,bind_ok]
    rfl

/-- Offsets in any order: each is mapped past the ranges that end by it, and told whether a range starts there and which base
register it now uses. -/
theorem relocation_exact (r : SectionRemapper) (f : Follows r) (off : Std.U64) :
    ∃ v b r', SectionRemapper.relocation r off = ok ((v,b,Kind r.section.rebase off.val),r') ∧
      v.val + removed (ranges r.section.dels) off.val = off.val ∧ (b = true ↔ Starts (ranges r.section.dels) off.val) ∧
      Follows r' ∧ r'.section = r.section := by
  obtain ⟨v,b,r',run,vv,bv,f',same,at_off⟩ := remap_deleted_exact r f off
  obtain ⟨i,walk,iv⟩ := sites_walk r' f'.good off (by have := f'.sites; rwa [at_off] at this)
  refine ⟨v,b,⟨r.section,r'.next,r'.removed,r'.previous,i⟩,?_,vv,bv,⟨f.good,?_,?_,?_⟩,rfl⟩
  · unfold SectionRemapper.relocation
    simp only [run,uncurry,bind_ok,walk,same]
  · have := f'.next; rwa [same] at this
  · have := f'.removed; rwa [same] at this
  · change i.val ≤ before _ r'.previous.val; rw [iv,same,at_off]

/-- Whether relaxation changed the instruction at `off`: it is in a deleted range, or uses another base register. -/
def Edited (t : SectionDels) (off : Nat) : Prop :=
  (∃ e ∈ ranges t.dels, e.1 ≤ off ∧ off < e.1 + e.2) ∨ ∃ s ∈ t.rebase.val, s.1.val = off

theorem rebased_exact (t : SectionDels) (good : Good t) (off : Std.U64) : SectionDels.rebased t off = ok (Kind t.rebase off.val) := by
  have top : before t.rebase off.val ≤ t.rebase.val.length := List.countP_le_length
  have edge := before_iff good.sites off.val
  unfold SectionDels.rebased
  by_cases empty : t.rebase.val = []
  · have : alloc.vec.Vec.is_empty t.rebase = ok true := by simp [alloc.vec.Vec.is_empty,empty]
    simp only [this,bind_ok,ite_true,Kind,empty]; rfl
  have : alloc.vec.Vec.is_empty t.rebase = ok false := by simp [alloc.vec.Vec.is_empty,empty]
  simp only [this,bind_ok,Bool.false_eq_true,ite_false]
  obtain ⟨c,conv,fits,large⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec off)
  simp only [conv,bind_ok]
  rcases Nat.lt_or_ge Std.U32.max off.val with big | le
  · rw [large big]
    simp only [core.result.Result.ok,core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]
    congr 1
    unfold Kind
    rw [List.find?_eq_none.mpr]; · rfl
    intro e _ h
    have := small e.1
    have h : e.1.val = off.val := by simpa using h
    scalar_tac
  obtain ⟨x,rfl,xv⟩ := fits le
  simp only [core.result.Result.ok,core.option.Try.branch,bind_ok,core.slice.Slice.binary_search_by_key]
  rw [kind_at good.sites]
  let cmp := core.slice.Slice.binary_search_by_key.compare
    SectionDels.rebased.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU32RebaseKindU32 core.cmp.OrdU32 x
  have step (i : Nat) (h : i < t.rebase.val.length) : cmp.call_mut () t.rebase.val[i] = ok (compare t.rebase.val[i].1.val off.val,()) := by
    rw [← xv]
    simp only [cmp,core.slice.Slice.binary_search_by_key.compare,
      SectionDels.rebased.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU32RebaseKindU32.call_mut,uncurry,bind_ok,bind_tc_ok,core.cmp.impls.OrdU32.cmp,liftFun2]
  have sorted (i j : Nat) (y : j < t.rebase.val.length) (lt : i < j) := List.pairwise_iff_getElem.mp good.sites i j (by omega) y lt
  by_cases hit : ∃ h : before t.rebase off.val < t.rebase.val.length, t.rebase.val[before t.rebase off.val].1.val = off.val
  · obtain ⟨h,e⟩ := hit
    have order : core.slice.Slice.binary_search_by.ordered cmp (alloc.vec.Vec.deref t.rebase) () (before t.rebase off.val) (before t.rebase off.val + 1) := by
      intro i y
      have y' : i < t.rebase.val.length := by rw [deref_val] at y; exact y
      simp only [deref_val]
      rw [step i y']
      by_cases c : i < before t.rebase off.val
      · rw [Nat.compare_eq_lt.mpr ((edge i y').mpr c),ite_eq_left c]
      · rw [ite_eq_right c]
        by_cases d : i < before t.rebase off.val + 1
        · have : i = before t.rebase off.val := by omega
          subst this
          rw [Nat.compare_eq_eq.mpr e,ite_eq_left d]
        · have := sorted _ i y' (show before t.rebase off.val < i by omega)
          rw [Nat.compare_eq_gt.mpr (by omega),ite_eq_right d]
    have run := core.slice.Slice.binary_search_by.eq cmp (alloc.vec.Vec.deref t.rebase) () _ _ (Nat.le_succ _) (by rw [deref_val]; omega) order
    refine (Straight.pass run _).trans ?_
    simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_succ_self,ite_true,core.result.Result.ok,bind_ok,core.option.Option.map,
      dite_eq_left h,e]
    have item := at_ t.rebase (Std.Usize.ofNatCore (before t.rebase off.val + 1 - 1) (by have := t.rebase.property; scalar_tac)) (by simpa using h)
    simp only [Usize.ofNatCore_val_eq,Nat.add_sub_cancel] at item
    refine (Straight.pass (x := t.rebase.val[before t.rebase off.val].2) ((Straight.pass item _).trans rfl) _).trans rfl
  · have order : core.slice.Slice.binary_search_by.ordered cmp (alloc.vec.Vec.deref t.rebase) () (before t.rebase off.val) (before t.rebase off.val) := by
      intro i y
      have y' : i < t.rebase.val.length := by rw [deref_val] at y; exact y
      simp only [deref_val]
      rw [step i y']
      by_cases c : i < before t.rebase off.val
      · rw [Nat.compare_eq_lt.mpr ((edge i y').mpr c),ite_eq_left c]
      · rw [ite_eq_right c,ite_eq_right c]
        have ge := mt (edge i y').mp c
        have ne : t.rebase.val[i].1.val ≠ off.val := by
          intro e
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with lt | same
          · have := sorted _ i y' lt
            have := mt (edge _ (show before t.rebase off.val < _ by omega)).mp (Nat.lt_irrefl _)
            omega
          · simp only [← same] at e; exact hit ⟨by omega,e⟩
        rw [Nat.compare_eq_gt.mpr (by omega)]
    have run := core.slice.Slice.binary_search_by.eq cmp (alloc.vec.Vec.deref t.rebase) () _ _ (Nat.le_refl _) (by rw [deref_val]; omega) order
    refine (Straight.pass run _).trans ?_
    simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_irrefl,ite_false,core.result.Result.ok,bind_ok,core.option.Option.map]
    congr 1
    split
    · rename_i h; exact (ite_eq_right fun e => hit ⟨h,e⟩).symm
    · rfl

theorem erased_exact (t : SectionDels) (good : Good t) (off : Std.U64) :
    ∃ b, SectionDels.erased t off = ok b ∧ (b = true ↔ Edited t off.val) := by
  have len := ranges_length t.dels
  have site : (Kind t.rebase off.val).isSome = true ↔ ∃ s ∈ t.rebase.val, s.1.val = off.val := by
    unfold Kind; rw [Option.isSome_map,List.find?_isSome]; simp
  obtain ⟨k,find,kv⟩ := started t off good _
    SectionDels.erased.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU32U32Bool off (fun r => by
      refine (Straight.pass (x := core.convert.num.FromU64U32.from r.1) rfl _).trans ?_
      rfl)
  have top : begun (ranges t.dels) off.val ≤ (ranges t.dels).length := List.countP_le_length
  have edge := begun_iff good.proper.1 off.val
  have rest (no : ¬ ∃ e ∈ ranges t.dels, e.1 ≤ off.val ∧ off.val < e.1 + e.2) :
      ∃ b, (do let o ← SectionDels.rebased t off; ok (core.option.Option.is_some o)) = ok b ∧ (b = true ↔ Edited t off.val) :=
    ⟨(Kind t.rebase off.val).isSome,(Straight.pass (rebased_exact t good off) _).trans rfl,
      site.trans ⟨.inr,fun h => h.resolve_left no⟩⟩
  unfold SectionDels.erased
  simp only [find,bind_ok]
  by_cases c : 0 < k.val
  swap
  · rw [ite_eq_right (show ¬ k > 0#usize from c)]
    refine rest ?_
    rintro ⟨e,m,le,_⟩
    obtain ⟨i,x,rfl⟩ := List.mem_iff_getElem.mp m
    have := (edge i x).mp le
    omega
  rw [ite_eq_left (show k > 0#usize from c)]
  obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize k 1#usize (by change 1 ≤ k.val; omega)
  have iv : i.val = k.val - 1 := iv
  have x : i.val < t.dels.val.length := by omega
  have get := at_ t.dels i x
  have here := ranges_get t.dels i.val x
  obtain ⟨stop,add,wadd,sv⟩ : ∃ v, core.convert.num.FromU64U32.from t.dels.val[i.val].1 + core.convert.num.FromU64U32.from t.dels.val[i.val].2 = ok v ∧
      Std.U64.wrapping_add (core.convert.num.FromU64U32.from t.dels.val[i.val].1) (core.convert.num.FromU64U32.from t.dels.val[i.val].2) = v ∧
      v.val = t.dels.val[i.val].1.val + t.dels.val[i.val].2.val := by
    have := small t.dels.val[i.val].1
    have := small t.dels.val[i.val].2
    obtain ⟨v,add,wadd,vv⟩ := Straight.plus64 (core.convert.num.FromU64U32.from t.dels.val[i.val].1) (core.convert.num.FromU64U32.from t.dels.val[i.val].2)
      (by rw [wide,wide]; scalar_tac)
    exact ⟨v,add,wadd,by rw [vv,wide,wide]⟩
  simp only [sub,wsub,lift,bind_ok,get,uncurry,add,wadd]
  have begins := (edge i.val (by omega)).mpr (by omega)
  by_cases d : off.val < stop.val
  · rw [ite_eq_left (show off < stop from d)]
    refine ⟨true,rfl,fun _ => .inl ⟨_,List.getElem_mem (by omega),begins,?_⟩,fun _ => rfl⟩
    rw [here]; change _ < t.dels.val[i.val].1.val + t.dels.val[i.val].2.val; omega
  · rw [ite_eq_right (show ¬ off < stop from d)]
    refine rest ?_
    rintro ⟨e,m,le,lt⟩
    obtain ⟨j,y,rfl⟩ := List.mem_iff_getElem.mp m
    have := (edge j y).mp le
    rcases Nat.lt_or_eq_of_le (show j ≤ i.val by omega) with less | same
    · have := order good.proper.1 j i.val (by omega) less
      omega
    · simp only [same,here] at lt
      have lt : off.val < t.dels.val[i.val].1.val + t.dels.val[i.val].2.val := lt
      omega

/-- The first edit is the smallest start of a range or site, so no offset below it is edited. -/
theorem first_edit_exact (t : SectionDels) (good : Good t) :
    ∃ o, SectionDels.first_edit t = ok o ∧
      (∀ v, o = some v → (∃ e ∈ ranges t.dels, e.1 = v.val) ∨ ∃ s ∈ t.rebase.val, s.1.val = v.val) ∧
      ∀ off, Edited t off → ∃ v, o = some v ∧ v.val ≤ off := by
  have dels_first (d : Std.U32 × Std.U32) (l) (e : t.dels.val = d :: l) (off : Nat) (h : ∃ e ∈ ranges t.dels, e.1 ≤ off ∧ off < e.1 + e.2) : d.1.val ≤ off := by
    obtain ⟨r,m,le,_⟩ := h
    have apart := good.proper.1
    simp only [Apart,ranges,e,List.map_cons,List.pairwise_cons,List.mem_cons] at apart m
    rcases m with rfl | m
    · exact le
    · have : d.1.val + d.2.val ≤ r.1 := apart.1 r m
      omega
  have sites_first (d : Std.U32 × RebaseKind) (l) (e : t.rebase.val = d :: l) (off : Nat) (h : ∃ s ∈ t.rebase.val, s.1.val = off) : d.1.val ≤ off := by
    obtain ⟨r,m,rfl⟩ := h
    have sorted := good.sites
    simp only [e,List.pairwise_cons,List.mem_cons] at sorted m
    rcases m with rfl | m
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (sorted.1 r m)
  unfold SectionDels.first_edit
  simp only [core.slice.Slice.first,deref_val,bind_ok]
  unfold Edited
  cases dl : t.dels.val with
  | nil =>
    have no (off : Nat) : ¬ ∃ e ∈ ranges t.dels, e.1 ≤ off ∧ off < e.1 + e.2 := by simp [ranges,dl]
    cases rl : t.rebase.val with
    | nil =>
      refine ⟨none,rfl,nofun,fun off h => ?_⟩
      rcases h with h | ⟨_,m,_⟩
      · exact absurd h (no off)
      · simp at m
    | cons s l =>
      refine ⟨some (core.convert.num.FromU64U32.from s.1),by simp only [List.head?_nil,List.head?_cons,uncurry,lift,bind_ok],fun v e => ?_,fun off h => ⟨_,rfl,?_⟩⟩
      · cases e; exact .inr ⟨s,List.mem_cons_self,(wide _).symm⟩
      · rw [wide]; exact sites_first s l rl off (by rw [rl]; exact h.resolve_left (no off))
  | cons d m =>
    have first_mem : num d ∈ ranges t.dels := by simp [ranges,dl]
    cases rl : t.rebase.val with
    | nil =>
      refine ⟨some (core.convert.num.FromU64U32.from d.1),by simp only [List.head?_nil,List.head?_cons,uncurry,lift,bind_ok],fun v e => ?_,fun off h => ⟨_,rfl,?_⟩⟩
      · cases e; exact .inl ⟨_,first_mem,(wide _).symm⟩
      · rw [wide]; exact dels_first d m dl off (h.resolve_right (by simp))
    | cons s l =>
      obtain ⟨n,min_,nv⟩ : ∃ n, core.cmp.impls.OrdU32.min d.1 s.1 = n ∧ n.val = min d.1.val s.1.val := by
        refine ⟨_,rfl,?_⟩
        rcases Nat.le_total d.1.val s.1.val with h | h <;> simp [h]
      refine ⟨some (core.convert.num.FromU64U32.from n),?_,fun v e => ?_,fun off h => ⟨_,rfl,?_⟩⟩
      · simp only [List.head?_cons,uncurry,min_,lift,bind_ok]
      · cases e
        rcases Nat.le_total d.1.val s.1.val with h | h
        · exact .inl ⟨_,first_mem,by rw [wide,nv,Nat.min_eq_left h]; rfl⟩
        · exact .inr ⟨s,List.mem_cons_self,by rw [wide,nv,Nat.min_eq_right h]⟩
      · rw [wide,nv]
        rcases h with h | h
        · exact Nat.le_trans (Nat.min_le_left _ _) (dels_first d m dl off h)
        · exact Nat.le_trans (Nat.min_le_right _ _) (sites_first s l rl off (by rw [rl]; exact h))

#print axioms remapper_exact
#print axioms remap_exact
#print axioms remap_deleted_exact
#print axioms relocation_exact
#print axioms erased_exact
#print axioms first_edit_exact

end DelStream
