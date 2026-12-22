import Straight
import RangeIndex

/-! Each search node stores the largest end in its span. Skipping a span
whose largest end is too low, or whose starts are too high, loses no hit. -/
open Aeneas Aeneas.Std Result bald_range_index
namespace RangeTree

set_option linter.unusedSimpArgs false

/-- The entries from `lo` up to `hi`. -/
def span (l : List Entry) (lo hi : Nat) : List Entry := (l.drop lo).take (hi - lo)

/-- The span's node is its middle entry, whose `maximum` bounds every end. -/
inductive Tree (l : List Entry) : Nat → Nat → Nat → Prop
  | empty (lo) : Tree l lo lo 0
  | node (lo hi left right) (e : Entry) : lo < hi → l[lo + (hi - lo) / 2]? = some e →
      Tree l lo (lo + (hi - lo) / 2) left → Tree l (lo + (hi - lo) / 2 + 1) hi right →
      e.maximum.val = max (max left right) e.end.val → Tree l lo hi e.maximum.val

theorem Tree.cut {l lo hi m} (t : Tree l lo hi m) : lo = hi ∨ ∃ left right e, lo < hi ∧
    l[lo + (hi - lo) / 2]? = some e ∧ Tree l lo (lo + (hi - lo) / 2) left ∧
    Tree l (lo + (hi - lo) / 2 + 1) hi right ∧ e.maximum.val = max (max left right) e.end.val ∧
    m = e.maximum.val := by
  cases t with
  | empty => exact .inl rfl
  | node _ _ left right e less at_ tl tr is => exact .inr ⟨left,right,e,less,at_,tl,tr,is,rfl⟩

theorem Tree.agree {l l' : List Entry} {lo hi m} (t : Tree l lo hi m)
    (same : ∀ i, lo ≤ i → i < hi → l'[i]? = l[i]?) : Tree l' lo hi m := by
  induction t with
  | empty lo => exact .empty lo
  | node lo hi left right e less at_ _ _ is ihl ihr =>
    exact .node lo hi left right e less (by rw [same _ (by omega) (by omega)]; exact at_)
      (ihl fun i a b => same i a (by omega)) (ihr fun i a b => same i (by omega) b) is

theorem split (l : List Entry) (lo hi : Nat) (e : Entry) (less : lo < hi)
    (at_ : l[lo + (hi - lo) / 2]? = some e) :
    span l lo hi = span l lo (lo + (hi - lo) / 2) ++ e :: span l (lo + (hi - lo) / 2 + 1) hi := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp at_
  unfold span
  have cut : hi - lo = (hi - lo) / 2 + ((hi - lo) - (hi - lo) / 2) := by omega
  conv_lhs => rw [cut,List.take_add]
  rw [show lo + (hi - lo) / 2 - lo = (hi - lo) / 2 by omega,List.drop_drop,List.drop_eq_getElem_cons inside,is,
    show hi - lo - (hi - lo) / 2 = (hi - (lo + (hi - lo) / 2 + 1)) + 1 by omega,List.take_succ_cons]

theorem Tree.bounds {l lo hi m} (t : Tree l lo hi m) : ∀ e ∈ span l lo hi, e.end.val ≤ m := by
  induction t with
  | empty lo => simp [span]
  | node lo hi left right e less at_ _ _ is ihl ihr =>
    rw [split l lo hi e less at_]
    intro x mem
    rcases List.mem_append.mp mem with h | h
    · have := ihl x h; omega
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ihr x h; omega

/-- Half-open ranges overlap. -/
def Hits (range : core.ops.range.Range Std.Usize) (e : Entry) : Bool :=
  e.start.val < range.end.val ∧ range.start.val < e.end.val

/-- Entries are in order of their starts. -/
def Sorted (l : List Entry) : Prop := l.Pairwise fun a b => a.start.val ≤ b.start.val

theorem middle_run (lo hi : Std.Usize) (less : lo.val < hi.val) :
    ∃ d h m n, hi - lo = ok d ∧ Std.Usize.wrapping_sub hi lo = d ∧ d.val = hi.val - lo.val ∧
      d / 2#usize = ok h ∧ lo + h = ok m ∧ Std.Usize.wrapping_add lo h = m ∧
      m.val = lo.val + (hi.val - lo.val) / 2 ∧
      m + 1#usize = ok n ∧ Std.Usize.wrapping_add m 1#usize = n ∧ n.val = m.val + 1 := by
  obtain ⟨d,sub,wsub,is⟩ := Straight.minusSize hi lo (by omega)
  obtain ⟨h,div,half⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
  have half' : h.val = d.val / 2 := by simpa using half
  have top : hi.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨m,add,wadd,sum⟩ := Straight.plusSize lo h (by omega)
  obtain ⟨n,next,wnext,after⟩ := Straight.plusSize m 1#usize (by change m.val + 1 ≤ _; omega)
  exact ⟨d,h,m,n,sub,wsub,is,div,add,wadd,by omega,next,wnext,after⟩

theorem read (v : alloc.vec.Vec Entry) (i : Std.Usize) (e : Entry) (at_ : v.val[i.val]? = some e) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Entry) v i = ok e := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize,at_]

theorem pushed (v : alloc.vec.Vec Std.Usize) (x : Std.Usize) (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by simpa using room))
  exact ⟨w,run,by simpa using is⟩

theorem find_hits (self : Index) (range : core.ops.range.Range Std.Usize) (sorted : Sorted self.entries.val)
    (lo hi : Std.Usize) (m : Nat) (t : Tree self.entries.val lo.val hi.val m)
    (hits : alloc.vec.Vec Std.Usize) (room : hits.val.length + (hi.val - lo.val) ≤ Std.Usize.max) :
    Index.find self lo hi range hits ⦃ out =>
      out.val = hits.val ++ ((span self.entries.val lo.val hi.val).filter (Hits range)).map (·.id) ⦄ := by
  generalize size : hi.val - lo.val = n
  induction n using Nat.strong_induction_on generalizing lo hi m hits with
  | _ n ih =>
  rw [Index.find]
  rcases t.cut with none | ⟨left,right,e,less,at_,tl,tr,is,_⟩
  · have equal : lo = hi := UScalar.eq_of_val_eq none
    simp [equal,span]
  have distinct : ¬ lo = hi := fun h => by subst h; omega
  obtain ⟨d,h,mid,next,sub,wsub,_,div,add,wadd,ism,inc,winc,isn⟩ := middle_run lo hi less
  rw [← ism] at at_ tl tr
  have cut := split self.entries.val lo.val hi.val e less (by rw [← ism]; exact at_)
  rw [← ism] at cut
  have ends := (Tree.node lo.val hi.val left right e less (by rw [← ism]; exact at_)
    (by rw [← ism]; exact tl) (by rw [← ism]; exact tr) is).bounds
  simp only [distinct,ite_false,lift,bind_ok,sub,wsub,div,add,wadd,read self.entries mid e at_]
  by_cases low : e.maximum ≤ range.start
  · have none : (span self.entries.val lo.val hi.val).filter (Hits range) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x mem
      have := ends x mem
      have low' : e.maximum.val ≤ range.start.val := low
      simp [Hits]
      omega
    simp [low,none]
  obtain ⟨h1,run1,is1⟩ := Straight.result (ih (mid.val - lo.val) (by omega) lo mid left tl hits (by omega) rfl)
  have count : ((span self.entries.val lo.val mid.val).filter (Hits range)).length ≤ mid.val - lo.val :=
    (List.length_filter_le _ _).trans (by simp [span])
  have len1 : h1.val.length ≤ hits.val.length + (mid.val - lo.val) := by
    rw [is1]; simp; omega
  simp only [low,ite_false,run1,bind_ok]
  by_cases before : e.start < range.end
  case neg =>
    have before' : range.end.val ≤ e.start.val := Nat.not_lt.mp before
    have none : (e :: span self.entries.val next.val hi.val).filter (Hits range) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x mem
      have later : e.start.val ≤ x.start.val := by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.le_refl _
        · obtain ⟨inside,here⟩ := List.getElem?_eq_some_iff.mp at_
          have part : (self.entries.val.drop mid.val).Pairwise fun a b => a.start.val ≤ b.start.val :=
            sorted.sublist (List.drop_sublist _ _)
          rw [List.drop_eq_getElem_cons inside,here,← isn] at part
          exact (List.pairwise_cons.mp part).1 x (List.mem_of_mem_take mem)
      simp [Hits]
      omega
    simp only [before,ite_false,WP.spec_ok]
    rw [cut,← isn,List.filter_append,none,is1]
    simp
  have before' : e.start.val < range.end.val := before
  obtain ⟨h2,run2,is2,len2⟩ : ∃ h2, (if e.end > range.start then alloc.vec.Vec.push h1 e.id else ok h1) = ok h2 ∧
      h2.val = h1.val ++ (([e].filter (Hits range)).map (·.id)) ∧ h2.val.length ≤ h1.val.length + 1 := by
    by_cases after : e.end > range.start
    · have after' : range.start.val < e.end.val := after
      obtain ⟨w,run,is⟩ := pushed h1 e.id (by omega)
      exact ⟨w,by simp only [after,ite_true,run],by simp [is,Hits,before',after'],by simp [is]⟩
    · have after' : ¬ range.start.val < e.end.val := after
      exact ⟨h1,by simp only [after,ite_false],by simp [Hits,after'],by omega⟩
  obtain ⟨h3,run3,is3⟩ := Straight.result
    (ih (hi.val - next.val) (by omega) next hi right (by rw [isn]; exact tr) h2 (by omega) rfl)
  simp only [before,ite_true,run2,bind_ok,inc,winc,run3,WP.spec_ok]
  rw [is3,is2,is1,cut,← isn,List.filter_append,List.map_append,
    show e :: span self.entries.val next.val hi.val = [e] ++ span self.entries.val next.val hi.val from rfl,
    List.filter_append,List.map_append]
  simp only [List.append_assoc]

/-- Everything but the search field. -/
def content (e : Entry) : Std.Usize × Std.Usize × Std.Usize := (e.start,e.end,e.id)

theorem wrote (v : alloc.vec.Vec Entry) (i : Std.Usize) (e : Entry) (at_ : v.val[i.val]? = some e) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Entry) v i = ok (e,v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,at_]

theorem build_tree (self : Index) (lo hi : Std.Usize) (order : lo.val ≤ hi.val)
    (inside : hi.val ≤ self.entries.val.length) :
    Index.build self lo hi ⦃ (m,built) =>
      Tree built.entries.val lo.val hi.val m.val ∧
      (∀ i, i < lo.val ∨ hi.val ≤ i → built.entries.val[i]? = self.entries.val[i]?) ∧
      built.entries.val.map content = self.entries.val.map content ⦄ := by
  generalize size : hi.val - lo.val = n
  induction n using Nat.strong_induction_on generalizing lo hi self with
  | _ n ih =>
  rw [Index.build]
  by_cases equal : lo = hi
  · subst equal
    simp only [ite_true,WP.spec_ok]
    exact ⟨.empty _,fun _ _ => rfl,rfl⟩
  have less : lo.val < hi.val := Nat.lt_of_le_of_ne order fun e => equal (UScalar.eq_of_val_eq e)
  obtain ⟨d,h,mid,next,sub,wsub,isd,div,add,wadd,ism,inc,winc,isn⟩ := middle_run lo hi less
  by_cases one : d = 1#usize
  · have unit : hi.val = lo.val + 1 := by
      have := congrArg UScalar.val one
      simp at this
      omega
    obtain ⟨e,at_⟩ : ∃ e, self.entries.val[lo.val]? = some e := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    simp only [equal,ite_false,lift,bind_ok,sub,wsub,one,ite_true,read self.entries lo e at_,
      wrote self.entries lo e at_,WP.spec_ok,alloc.vec.Vec.set_val_eq]
    refine ⟨?_,fun i out => by rw [List.getElem?_set_ne (by omega)],?_⟩
    · have half : lo.val + (hi.val - lo.val) / 2 = lo.val := by omega
      refine .node lo.val hi.val 0 0 {e with maximum := e.end} less ?_ ?_ ?_ (by simp)
      · rw [half,List.getElem?_set_self (by omega)]
      · rw [half]; exact .empty _
      · rw [half,unit]; exact .empty _
    · rw [List.map_set]
      apply List.set_eq_of_getElem?_eq
      simp [at_,content]
  · obtain ⟨⟨left,s1⟩,run1,tl,out1,same1⟩ := Straight.result
      (ih (mid.val - lo.val) (by omega) self lo mid (by omega) (by omega) rfl)
    have len1 : s1.entries.val.length = self.entries.val.length := by simpa using congrArg List.length same1
    have two : hi.val ≠ lo.val + 1 := fun e => one (UScalar.eq_of_val_eq (by simp; omega))
    obtain ⟨⟨right,s2⟩,run2,tr,out2,same2⟩ := Straight.result
      (ih (hi.val - next.val) (by omega) s1 next hi (by omega) (by omega) rfl)
    have len2 : s2.entries.val.length = s1.entries.val.length := by simpa using congrArg List.length same2
    obtain ⟨e,at_⟩ : ∃ e, s2.entries.val[mid.val]? = some e := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    simp only [equal,ite_false,lift,bind_ok,sub,wsub,one,div,add,wadd,run1,inc,winc,run2,
      read s2.entries mid e at_,wrote s2.entries mid e at_,WP.spec_ok,alloc.vec.Vec.set_val_eq]
    refine ⟨?_,fun i out => ?_,?_⟩
    · refine .node lo.val hi.val left.val right.val
        {e with maximum := core.cmp.impls.OrdUsize.max (core.cmp.impls.OrdUsize.max left right) e.end}
        less ?_ ?_ ?_ ?_
      · rw [← ism,List.getElem?_set_self (by omega)]
      · rw [← ism]
        exact tl.agree fun i _ b => by rw [List.getElem?_set_ne (by omega),out2 i (by omega)]
      · rw [← ism,← isn]
        exact tr.agree fun i a _ => by rw [List.getElem?_set_ne (by omega)]
      · simp
    · rw [List.getElem?_set_ne (by omega),out2 i (by omega),out1 i (by omega)]
    · rw [List.map_set,← same1,← same2]
      apply List.set_eq_of_getElem?_eq
      simp [at_,content]

/-- Half-open ranges overlap, from the fields that `build` keeps. -/
def Overlaps (range : core.ops.range.Range Std.Usize) (e : Std.Usize × Std.Usize × Std.Usize) : Bool :=
  e.1.val < range.end.val ∧ range.start.val < e.2.1.val

/-- A search of the built index finds exactly the overlapping entries,
in order, whatever the stored maxima were before. -/
theorem overlapping (self : Index) (range : core.ops.range.Range Std.Usize) (all : Std.Usize)
    (sorted : Sorted self.entries.val) (whole : all.val = self.entries.val.length)
    (none : alloc.vec.Vec Std.Usize) (empty : none.val = []) :
    (do let (_,built) ← Index.build self 0#usize all; Index.find built 0#usize all range none)
      ⦃ out => out.val = ((self.entries.val.map content).filter (Overlaps range)).map (·.2.2) ⦄ := by
  obtain ⟨⟨m,built⟩,run,tree,_,same⟩ := Straight.result (build_tree self 0#usize all (by simp) (by omega))
  have starts (l : List Entry) : Sorted l ↔ (l.map content).Pairwise fun a b => a.1.val ≤ b.1.val := by
    rw [List.pairwise_map]; rfl
  have sorted' : Sorted built.entries.val := by rw [starts,same,← starts]; exact sorted
  have len : built.entries.val.length = self.entries.val.length := by simpa using congrArg List.length same
  have top : all.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨out,search,is⟩ := Straight.result (find_hits built range sorted' 0#usize all m.val tree none
    (by simp [empty]; omega))
  simp only [run,bind_ok,search,WP.spec_ok]
  have full : span built.entries.val (0#usize : Std.Usize).val all.val = built.entries.val := by
    simp [span,whole,← len]
  rw [is,full,empty,← same,List.filter_map,List.map_map]
  rfl

#print axioms find_hits
#print axioms build_tree
#print axioms overlapping
end RangeTree
