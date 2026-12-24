import LayoutBinConstructors
import ConstructorOrder
import ParLaws
import Straight

/-! Bald's sort of constructors in GNU mode gives the order of
`ConstructorOrder`, if every priority is a number. -/
open Aeneas Aeneas.Std Result
namespace ConstructorSort
open bald_layout_bin_constructors ConstructorOrder
-- Subtraction is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false

abbrev Id := bald_input_types.InputSectionId
abbrev Item := Id × bald_layout_bin_names.InitPriority

def number (x : Item) : Nat := UScalar.val (ty := .U32) x.2
def spot (a : Id) : Nat × Nat := (UScalar.val (ty := .U32) a.file,UScalar.val (ty := .U32) a.section)

/-- The default priority is the largest number. -/
def entry (title : Id → List Nat) (x : Item) : Entry :=
  ⟨if number x = 2^32 - 1 then none else some (number x),title x.1,spot x.1⟩

/-- The section has no suffix, or a number that LinkArrays accepts. -/
def Numbered (x : Item) : Prop := number x = 2^32 - 1 ∨ number x ≤ 65535

/-- What `names` has to do: compare the names of two inputs. -/
def Compares {F : Type} (inst : core.ops.function.Fn F (Id × Id) Ordering) (f : F) (title : Id → List Nat) : Prop :=
  ∀ a b, ∃ o, inst.call f (a,b) = ok o ∧ (o = .lt ↔ title a < title b) ∧ (o = .eq ↔ title a = title b)

private theorem cmp32 (a b : Std.U32) : core.cmp.impls.OrdU32.cmp a b = compare a.val b.val := by
  rfl

private theorem ids (a b : Id) : ∃ o, bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp a b = ok o ∧
    (o = .lt ↔ earlier (spot a) (spot b)) ∧ (o = .eq ↔ spot a = spot b) := by
  obtain ⟨f,s⟩ := a
  obtain ⟨g,t⟩ := b
  change Std.U32 at f s g t
  unfold bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp
  simp only [bald_input_types.FileId.Insts.CoreCmpOrd.cmp,bald_input_types.SectionId.Insts.CoreCmpOrd.cmp,cmp32,bind_ok,
    spot,earlier,Prod.mk.injEq]
  rcases Nat.lt_trichotomy f.val g.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]
    exact ⟨.lt,rfl,by simp [h],by simp; omega⟩
  · rw [Nat.compare_eq_eq.mpr h]
    refine ⟨_,rfl,?_,?_⟩
    · rw [Nat.compare_eq_lt]; omega
    · rw [Nat.compare_eq_eq]; omega
  · rw [Nat.compare_eq_gt.mpr h]
    exact ⟨.gt,rfl,by simp; omega,by simp; omega⟩

private theorem ranks (title : Id → List Nat) (x : Item) :
    rank (entry title x) = (if number x = 2^32 - 1 then 65536 else number x) ∧
      ((entry title x).priority = none ↔ number x = 2^32 - 1) := by
  unfold entry rank
  by_cases e : number x = 2^32 - 1
  · simp [e]
  · simp only [ite_eq_right e]
    exact ⟨rfl,by simp [show number x ≠ 4294967295 from e]⟩

theorem small (title : Id → List Nat) (x : Item) (h : Numbered x) : Small (entry title x) := by
  intro n is
  unfold entry at is
  by_cases e : number x = 2^32 - 1
  · simp [e] at is
  · simp [e] at is
    rcases h with h | h <;> omega

/-- Two numbers compare as numbers. -/
private theorem numbers (p q : Std.U32) (hp : p.val = 2^32 - 1 ∨ p.val ≤ 65535) (hq : q.val = 2^32 - 1 ∨ q.val ≤ 65535) :
    bald_layout_bin_names.InitPriority.gnu_compare p q = ok (some (compare p.val q.val)) := by
  obtain ⟨m,sub,sub',mv⟩ := Straight.minus32 core.num.U32.MAX 1#u32 (by decide)
  replace mv : m.val = 2^32 - 2 := mv
  have np : p ≠ m := by rintro rfl; omega
  have nq : q ≠ m := by rintro rfl; omega
  unfold bald_layout_bin_names.InitPriority.gnu_compare
  simp only [bald_layout_bin_names.InitPriority.Insts.CoreCmpPartialEqInitPriority.eq,
    bald_layout_bin_names.InitPriority.Insts.CoreCmpOrd.cmp,cmp32,bind_ok,sub,sub',lift,np,nq,ite_false]
  split <;> [rfl; split <;> rfl]

private theorem default_ (r : Std.U32) : r = bald_layout_bin_names.InitPriority.GNU_DEFAULT ↔ r.val = 2^32 - 1 := by
  have : bald_layout_bin_names.InitPriority.GNU_DEFAULT = core.num.U32.MAX := by
    unfold bald_layout_bin_names.InitPriority.GNU_DEFAULT
    rfl
  rw [this]
  exact ⟨fun e => e ▸ rfl,fun e => UScalar.eq_of_val_eq e⟩

/-- Names decide only between equal numbers. -/
private theorem gnu_exact {T : Type} (inst : core.ops.function.FnOnce T Unit Ordering) (t : T) (p q : Std.U32)
    (hp : p.val = 2^32 - 1 ∨ p.val ≤ 65535) (hq : q.val = 2^32 - 1 ∨ q.val ≤ 65535) :
    gnu_order inst p q false t = if p.val < q.val then ok .lt else if q.val < p.val then ok .gt
      else if p.val = 2^32 - 1 then ok .eq else inst.call_once t () := by
  unfold gnu_order
  refine (Straight.pass (numbers p q hp hq) _).trans ?_
  rcases Nat.lt_trichotomy p.val q.val with h | h | h
  · simp only [Nat.compare_eq_lt.mpr h,h,ite_true]
  · rw [ite_eq_right (show ¬p.val < q.val by omega),ite_eq_right (show ¬q.val < p.val by omega)]
    simp only [Nat.compare_eq_eq.mpr h,ite_false,Bool.false_eq_true]
    refine (Straight.pass (x := decide (p = bald_layout_bin_names.InitPriority.GNU_DEFAULT)) rfl _).trans ?_
    simp only [decide_eq_true_eq,default_ p]
  · simp only [Nat.compare_eq_gt.mpr h,h,Nat.lt_asymm h,ite_true,ite_false]

/-- The comparison of the sort. -/
theorem below_exact {F : Type} (inst : core.ops.function.Fn F (Id × Id) Ordering) (f : F) (title : Id → List Nat)
    (names : Compares inst f title) (x y : Item) (hx : Numbered x) (hy : Numbered y) :
    ∃ o, sort_gnu_inits.closure.Insts.CoreOpsFunctionFnPairShared3PairInputSectionIdInitPriorityShared4PairInputSectionIdInitPriorityOrdering.call
      inst (false,f) (x,y) = ok o ∧ (o = .lt ↔ Below (entry title x) (entry title y)) := by
  obtain ⟨rx,dx⟩ := ranks title x
  obtain ⟨ry,dy⟩ := ranks title y
  obtain ⟨a,p⟩ := x
  obtain ⟨b,q⟩ := y
  change Std.U32 at p q
  obtain ⟨n,called,nl,ne⟩ := names a b
  obtain ⟨i,idrun,il,_⟩ := ids a b
  have nx : number (a,p) = p.val := rfl
  have ny : number (b,q) = q.val := rfl
  rw [nx] at rx dx
  rw [ny] at ry dy
  have less : rank (entry title (a,p)) < rank (entry title (b,q)) ↔ p.val < q.val := by
    rw [rx,ry]
    unfold Numbered at hx hy
    rw [nx] at hx
    rw [ny] at hy
    split <;> split <;> omega
  have same : rank (entry title (a,p)) = rank (entry title (b,q)) ↔ p.val = q.val := by
    rw [rx,ry]
    unfold Numbered at hx hy
    rw [nx] at hx
    rw [ny] at hy
    split <;> split <;> omega
  unfold sort_gnu_inits.closure.Insts.CoreOpsFunctionFnPairShared3PairInputSectionIdInitPriorityShared4PairInputSectionIdInitPriorityOrdering.call Below
  rw [less,same]
  have first := gnu_exact (sort_gnu_inits.closure.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering inst) (f,a,b) p q hx hy
  rcases Nat.lt_trichotomy p.val q.val with h | h | h
  · refine ⟨.lt,?_,by simp [h]⟩
    rw [ite_eq_left h] at first
    exact Straight.pass first _
  · have no : ¬p.val < q.val := by omega
    have no' : ¬q.val < p.val := by omega
    rw [ite_eq_right no,ite_eq_right no'] at first
    by_cases d : p.val = 2^32 - 1
    · refine ⟨i,?_,?_⟩
      · rw [ite_eq_left d] at first
        exact (Straight.pass first _).trans idrun
      · rw [il]
        have none_ := dx.mpr d
        constructor
        · exact fun e => .inr ⟨h,.inr ⟨.inl none_,e⟩⟩
        · rintro (x | ⟨_,⟨x,_⟩ | ⟨_,x⟩⟩)
          · exact absurd x no
          · exact absurd none_ x
          · exact x
    · have some_ : (entry title (a,p)).priority ≠ none := fun x => d (dx.mp x)
      refine ⟨if n = .eq then i else n,?_,?_⟩
      · rw [ite_eq_right d] at first
        refine (Straight.pass (first.trans called) _).trans ?_
        cases n <;> first | exact idrun | rfl
      · have result : (if n = .eq then i else n) = .lt ↔ title a < title b ∨ (title a = title b ∧ earlier (spot a) (spot b)) := by
          rw [← nl,← ne,← il]
          cases n <;> simp
        rw [result]
        constructor
        · rintro (x | ⟨x,y⟩)
          · exact .inr ⟨h,.inl ⟨some_,x⟩⟩
          · exact .inr ⟨h,.inr ⟨.inr x,y⟩⟩
        · rintro (x | ⟨_,⟨_,x⟩ | ⟨x | x,y⟩⟩)
          · exact absurd x no
          · exact .inl x
          · exact absurd x some_
          · exact .inr ⟨x,y⟩
  · have no : ¬p.val < q.val := by omega
    refine ⟨.gt,?_,by simp; omega⟩
    rw [ite_eq_right no,ite_eq_left h] at first
    exact Straight.pass first _

private theorem unnumbered {F : Type} (inst : core.ops.function.Fn F (Id × Id) Ordering) (s : Slice Item)
    (all : ∀ x ∈ s.val, Numbered x) : ∃ rest, core.slice.iter.IteratorSliceIter.any
      (sort_gnu_inits.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairInputSectionIdInitPriorityBool inst) ⟨s,0⟩ () =
        ok (false,rest) := by
  have never : ∀ x ∈ s.val.drop 0, (sort_gnu_inits.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairInputSectionIdInitPriorityBool
      inst).call_mut () x = ok (false,()) := by
    rintro ⟨a,p⟩ m
    have h := all _ (List.mem_of_mem_drop m)
    exact (Straight.pass (numbers p p h h) _).trans rfl
  obtain ⟨rest,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0).any
    (sort_gnu_inits.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairInputSectionIdInitPriorityBool inst) () (fun _ => false) never
  exact ⟨rest,run.trans (by simp)⟩

/-- Bald's order of the constructors of one array, without --sort-section=name. -/
theorem sort_exact {F : Type} (inst : core.ops.function.Fn F (Id × Id) Ordering) (f : F) (title : Id → List Nat)
    (names : Compares inst f title) (s : Slice Item) (all : ∀ x ∈ s.val, Numbered x) :
    ∃ out, sort_gnu_inits inst false s f = ok out ∧ out.val.Perm s.val ∧
      out.val.Pairwise fun x y => ¬Below (entry title y) (entry title x) := by
  classical
  obtain ⟨rest,found⟩ := unnumbered inst s all
  let below (x y : Item) : Bool := decide (Below (entry title x) (entry title y))
  have order : bald_par.sort.Order (fun a b : Item => do
      let r ← (sort_gnu_inits.closure.Insts.CoreOpsFunctionFnMutPairShared3PairInputSectionIdInitPriorityShared4PairInputSectionIdInitPriorityOrdering
        inst).call_mut ((false,f) : Bool × F) (a,b)
      ok r.1) s.val below := by
    refine ⟨fun a ha b hb => ?_,fun a ha b hb h => ?_,fun a ha b hb c hc h k => ?_⟩
    · obtain ⟨o,run,is⟩ := below_exact inst f title names a b (all a ha) (all b hb)
      refine ⟨o,?_,by rw [is]; simp [below]⟩
      exact Straight.pass (x := (o,((false,f) : Bool × F))) (Straight.pass run _) _
    · simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at h ⊢
      exact fun k => Below.irrefl _ (Below.trans (small title a (all a ha)) (small title b (all b hb)) (small title a (all a ha)) h k)
    · simp only [below,decide_eq_false_iff_not] at h k ⊢
      exact Below.away (small title a (all a ha)) (small title b (all b hb)) (small title c (all c hc)) h k
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok order
  refine ⟨out,?_,?_,?_⟩
  · unfold sort_gnu_inits
    have start : core.slice.Slice.iter s = ok ⟨s,0⟩ := rfl
    refine (Straight.pass start _).trans ((Straight.pass found _).trans ?_)
    exact run
  · rw [is]
    exact List.mergeSort_perm ..
  · rw [is]
    refine (ParLaws.mergeSort_ordered order.2.1 order.2.2).imp ?_
    intro x y h
    simpa [below] using h

#print axioms below_exact
#print axioms sort_exact
end ConstructorSort
