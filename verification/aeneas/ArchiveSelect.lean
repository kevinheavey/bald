import ElfReplaceReach
import Straight

/-! Which archive members a relink loads: those that a scan of the command line would, for any number of inputs,
archives and references. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reach
namespace ArchiveSelect

/-- The strong references of each owner. Reference `k` of owner `i` is to a name that `at_ i k` defines, if any does. -/
structure Graph where
  size : Nat
  direct : Nat
  count : Nat → Nat
  at_ : Nat → Nat → Option Nat
  /-- The place of each owner's file on the command line, if archives are searched once and in order. -/
  place : Option (Nat → Nat)

def Graph.asks (g : Graph) (i j : Nat) : Prop := ∃ k < g.count i, g.at_ i k = some j
/-- The archive of `j` is not yet behind the scan when `i` is loaded. -/
def Graph.ahead (g : Graph) (i j : Nat) : Prop := ∀ p, g.place = some p → p i ≤ p j

inductive Loaded (g : Graph) : Nat → Prop
  | direct {i} : i < g.direct → Loaded g i
  | asked {i j} : Loaded g i → g.asks i j → g.ahead i j → Loaded g j

/-! The same set by a scan of the command line. Each file is reached once. Objects are loaded as they come, and an
archive is searched until no member defines a name that something loaded so far refers to. -/

inductive Searched (g : Graph) (p : Nat → Nat) (before : Nat → Prop) (at_ : Nat) : Nat → Prop
  | kept {i} : before i → Searched g p before at_ i
  | direct {i} : i < g.direct → p i = at_ → Searched g p before at_ i
  | member {i j} : Searched g p before at_ i → g.asks i j → p j = at_ → Searched g p before at_ j

/-- What is loaded once the files before place `n` have been read. -/
def scan (g : Graph) (p : Nat → Nat) : Nat → Nat → Prop
  | 0 => fun _ => False
  | n + 1 => Searched g p (scan g p n) n

theorem scan_mono (g : Graph) (p : Nat → Nat) {m n : Nat} (le : m ≤ n) {i : Nat} (h : scan g p m i) : scan g p n i := by
  induction le with
  | refl => exact h
  | step _ ih => exact .kept ih

theorem loaded_scan (g : Graph) (p : Nat → Nat) (placed : g.place = some p) (i : Nat) :
    Loaded g i ↔ ∃ n, scan g p n i := by
  constructor
  · intro h
    refine ⟨p i + 1,?_⟩
    induction h with
    | direct lt => exact .direct lt rfl
    | asked _ ask ahead ih =>
      have le := ahead p placed
      exact .member (scan_mono g p (Nat.succ_le_succ le) ih) ask rfl
  · rintro ⟨n,h⟩
    have both : Loaded g i ∧ p i < n := by
      induction n generalizing i with
      | zero => exact h.elim
      | succ n ih =>
        induction h with
        | kept h => obtain ⟨a,b⟩ := ih _ h; exact ⟨a,by omega⟩
        | direct lt eq => exact ⟨.direct lt,by omega⟩
        | member _ ask eq step =>
          exact ⟨.asked step.1 ask (fun q hq => by rw [placed] at hq; cases hq; omega),by omega⟩
    exact both.1

/-! The translated worklist. -/

/-- What `Vec` promises as a stack: a push succeeds below the size limit and a pop takes an item that was pushed. -/
structure Lawful {S : Type} (inst : bald_gc_edges.walk.Stack S Std.Usize) (items : S → List Std.Usize) : Prop where
  empty : ∃ s, inst.coredefaultDefaultInst.default = ok s ∧ items s = []
  push : ∀ s x, (items s).length < Std.Usize.max → ∃ t, inst.push s x = ok t ∧ items t = x :: items s
  stop : ∀ s, items s = [] → ∃ t, inst.pop s = ok (none,t)
  pop : ∀ s x xs, items s = x :: xs → ∃ t, inst.pop s = ok (some x,t) ∧ items t = xs

/-- The callbacks and the slice of places describe `g`. -/
structure Reads (g : Graph) {T1 T2 : Type} (c : core.ops.function.Fn T1 Std.Usize Std.Usize)
    (q : core.ops.function.Fn T2 (Std.Usize × Std.Usize) (Option Std.Usize)) (t1 : T1) (t2 : T2)
    (places : Option (Slice Std.Usize)) : Prop where
  count : ∀ i : Std.Usize, i.val < g.size → ∃ n, c.call t1 i = ok n ∧ n.val = g.count i.val
  at_ : ∀ i k : Std.Usize, i.val < g.size → k.val < g.count i.val → ∃ o, q.call t2 (i,k) = ok o ∧
    o.map UScalar.val = g.at_ i.val k.val
  inside : ∀ i k j, i < g.size → k < g.count i → g.at_ i k = some j → j < g.size
  direct : g.direct ≤ g.size
  none_ : places = none → g.place = none
  some_ : ∀ s, places = some s → s.val.length = g.size ∧ ∃ p, g.place = some p ∧ ∀ i (h : i < s.val.length), p i = (s.val[i]).val

def on (sel : Slice Bool) (i : Nat) : Prop := sel.val[i]? = some true

theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

theorem get (sel : Slice Bool) (i : Std.Usize) (lt : i.val < sel.val.length) :
    ∃ b, Slice.index_usize sel i = ok b ∧ (b = true ↔ on sel i.val) := by
  refine ⟨sel.val[i.val],by simp [Slice.index_usize,lt],?_⟩
  simp [on,lt]

theorem mark (sel : Slice Bool) (i : Std.Usize) (lt : i.val < sel.val.length) : ∃ t, Slice.update sel i true = ok t ∧
    t.val.length = sel.val.length ∧ ∀ j, on t j ↔ j = i.val ∨ on sel j := by
  obtain ⟨t,run,is⟩ := Straight.result (Slice.update_spec sel i true (by simpa using lt))
  refine ⟨t,run,by simp [is],fun j => ?_⟩
  simp only [on,is]
  by_cases e : i.val = j
  · subst e; simp [lt]
  · simp [List.getElem?_set_ne e,Ne.symm e]

theorem reaches_ok {g : Graph} {T1 T2 : Type} {c : core.ops.function.Fn T1 Std.Usize Std.Usize}
    {q : core.ops.function.Fn T2 (Std.Usize × Std.Usize) (Option Std.Usize)} {t1 : T1} {t2 : T2}
    {places : Option (Slice Std.Usize)} (r : Reads g c q t1 t2 places) (i j : Std.Usize) (hi : i.val < g.size) (hj : j.val < g.size) :
    ∃ b, archive.reaches places i j = ok b ∧ (b = true ↔ g.ahead i.val j.val) := by
  cases h : places with
  | none => exact ⟨true,rfl,by simp [Graph.ahead,r.none_ h]⟩
  | some s =>
    obtain ⟨len,p,placed,is⟩ := r.some_ s h
    have a : i.val < s.val.length := by omega
    have b : j.val < s.val.length := by omega
    refine ⟨decide (s.val[i.val].val ≤ s.val[j.val].val),?_,?_⟩
    · simp [archive.reaches,Slice.index_usize,a,b,UScalar.le_equiv]
    · simp [Graph.ahead,placed,is _ a,is _ b]

/-- Selected owners are loaded ones. Each is still to visit or was visited, once. -/
structure Inv (g : Graph) (sel : Slice Bool) (seen todo : List Std.Usize) : Prop where
  len : sel.val.length = g.size
  sound : ∀ i, on sel i → Loaded g i
  nodup : (todo ++ seen).Nodup
  inside : ∀ x ∈ todo ++ seen, x.val < g.size
  cover : ∀ i, on sel i ↔ ∃ x ∈ todo ++ seen, x.val = i

theorem few {n : Nat} {xs : List Std.Usize} (nodup : xs.Nodup) (inside : ∀ x ∈ xs, x.val < n) : xs.length ≤ n := by
  have a : (xs.map UScalar.val).Nodup := nodup.map (fun _ _ h => UScalar.eq_of_val_eq h)
  have b : xs.map UScalar.val ⊆ List.range n := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (inside y hy)
  simpa using (a.subperm b).length_le

theorem Inv.fresh {g sel seen todo} (h : Inv g sel seen todo) {j : Std.Usize} (off : ¬on sel j.val) : j ∉ todo ++ seen :=
  fun m => off ((h.cover _).mpr ⟨j,m,rfl⟩)

theorem Inv.room {g sel seen todo} (h : Inv g sel seen todo) {j : Std.Usize} (lt : j.val < g.size) (off : ¬on sel j.val) :
    todo.length < Std.Usize.max := by
  have few_ := few (n := g.size) (xs := j :: (todo ++ seen)) (List.nodup_cons.mpr ⟨h.fresh off,h.nodup⟩)
    (by intro x m; rcases List.mem_cons.mp m with rfl | m; exacts [lt,h.inside x m])
  have most := sel.property
  have := h.len
  simp only [List.length_cons,List.length_append] at few_
  scalar_tac

theorem Inv.add {g sel seen todo} (h : Inv g sel seen todo) {j : Std.Usize} (lt : j.val < g.size) (off : ¬on sel j.val)
    (loaded : Loaded g j.val) {t : Slice Bool} (len : t.val.length = sel.val.length) (is : ∀ i, on t i ↔ i = j.val ∨ on sel i) :
    Inv g t seen (j :: todo) where
  len := len.trans h.len
  sound i o := by rcases (is i).mp o with rfl | o; exacts [loaded,h.sound i o]
  nodup := List.nodup_cons.mpr ⟨h.fresh off,h.nodup⟩
  inside x m := by rcases List.mem_cons.mp m with rfl | m; exacts [lt,h.inside x m]
  cover i := by
    rw [is,h.cover]
    constructor
    · rintro (rfl | ⟨x,m,e⟩)
      · exact ⟨j,by simp,rfl⟩
      · exact ⟨x,List.mem_cons_of_mem _ m,e⟩
    · rintro ⟨x,m,e⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl e.symm
      · exact .inr ⟨x,m,e⟩

section
variable {g : Graph} {S T1 T2 : Type} {inst : bald_gc_edges.walk.Stack S Std.Usize} {items : S → List Std.Usize}
  {c : core.ops.function.Fn T1 Std.Usize Std.Usize} {q : core.ops.function.Fn T2 (Std.Usize × Std.Usize) (Option Std.Usize)}
  {t1 : T1} {t2 : T2} {places : Option (Slice Std.Usize)}

theorem eager (law : Lawful inst items) (hi : Std.Usize) (dir : hi.val = g.direct) (le : g.direct ≤ g.size) (n : Nat) :
    ∀ (lo : Std.Usize) (sel : Slice Bool) (s : S), hi.val - lo.val = n → Inv g sel [] (items s) →
    ∃ sel' s', archive.select_loop0 inst ⟨lo,hi⟩ sel s = ok (sel',s') ∧ Inv g sel' [] (items s') ∧
      (∀ i, on sel i → on sel' i) ∧ ∀ i, lo.val ≤ i → i < hi.val → on sel' i := by
  induction n with
  | zero =>
    intro lo sel s len h
    refine ⟨sel,s,?_,h,fun _ x => x,fun i a b => by omega⟩
    rw [archive.select_loop0,loop.eq_1]
    simp only [archive.select_loop0.body,uncurry,next_none lo hi (by omega),bind_ok]
  | succ n ih =>
    intro lo sel s len h
    have lt : lo.val < hi.val := by omega
    obtain ⟨j,up,step⟩ := next_some lo hi lt
    obtain ⟨b,read,is⟩ := get sel lo (by rw [h.len]; omega)
    cases b with
    | true =>
      obtain ⟨sel',s',run,h',grow,all⟩ := ih j sel s (by omega) h
      refine ⟨sel',s',?_,h',grow,fun i a b => ?_⟩
      · rw [archive.select_loop0,loop.eq_1]
        simp only [archive.select_loop0.body,uncurry,step,read,bind_ok,ite_true]
        exact run
      · rcases Nat.eq_or_lt_of_le a with e | e
        · exact e ▸ grow _ (is.mp rfl)
        · exact all i (by omega) b
    | false =>
      have off : ¬on sel lo.val := fun x => by simpa using is.mpr x
      obtain ⟨t,write,len',marks⟩ := mark sel lo (by rw [h.len]; omega)
      obtain ⟨p,push,more⟩ := law.push s lo (h.room (by omega) off)
      have next : Inv g t [] (items p) := more ▸ h.add (by omega) off (.direct (by omega)) len' marks
      obtain ⟨sel',s',run,h',grow,all⟩ := ih j t p (by omega) next
      refine ⟨sel',s',?_,h',fun i x => grow i ((marks i).mpr (.inr x)),fun i a b => ?_⟩
      · rw [archive.select_loop0,loop.eq_1]
        simp only [archive.select_loop0.body,uncurry,step,read,bind_ok,Bool.false_eq_true,ite_false,write,push]
        exact run
      · rcases Nat.eq_or_lt_of_le a with e | e
        · exact grow _ ((marks i).mpr (.inl e.symm))
        · exact all i (by omega) b

/-- Visiting one owner loads what it asks for, unless one of its references cannot be read. -/
theorem visit (law : Lawful inst items) (r : Reads g c q t1 t2 places) (i hi : Std.Usize) (count : hi.val = g.count i.val)
    (seen : List Std.Usize) (mem : i ∈ seen) (n : Nat) :
    ∀ (lo : Std.Usize) (sel : Slice Bool) (s : S), hi.val - lo.val = n → Inv g sel seen (items s) →
    ∃ sel' s' o, archive.select_loop1_loop1 inst q ⟨lo,hi⟩ sel places t2 s i = ok (sel',s',o) ∧
      ((o = none ∧ Inv g sel' seen (items s') ∧ (∀ i, on sel i → on sel' i) ∧
        ∀ k, lo.val ≤ k → k < hi.val → ∃ j, g.at_ i.val k = some j ∧ (g.ahead i.val j → on sel' j)) ∨
       (o = some none ∧ ∃ k < g.count i.val, g.at_ i.val k = none)) := by
  induction n with
  | zero =>
    intro lo sel s len h
    refine ⟨sel,s,none,?_,.inl ⟨rfl,h,fun _ x => x,fun i a b => by omega⟩⟩
    rw [archive.select_loop1_loop1,loop.eq_1]
    simp only [archive.select_loop1_loop1.body,uncurry,next_none lo hi (by omega),bind_ok]
  | succ n ih =>
    intro lo sel s len h
    have lt : lo.val < hi.val := by omega
    have own := h.inside i (List.mem_append_right _ mem)
    obtain ⟨up,succ,step⟩ := next_some lo hi lt
    obtain ⟨o,call,at_⟩ := r.at_ i lo own (by omega)
    cases o with
    | none =>
      refine ⟨sel,s,some none,?_,.inr ⟨rfl,lo.val,by omega,at_.symm⟩⟩
      rw [archive.select_loop1_loop1,loop.eq_1]
      simp only [archive.select_loop1_loop1.body,uncurry,step,call,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some j =>
      replace at_ : g.at_ i.val lo.val = some j.val := at_.symm
      have hj := r.inside _ _ _ own (by omega) at_
      obtain ⟨a,test,ahead⟩ := reaches_ok r i j own hj
      obtain ⟨b,read,is⟩ := get sel j (by rw [h.len]; exact hj)
      have finish (t : Slice Bool) (p : S) (h' : Inv g t seen (items p)) (grow : ∀ i, on sel i → on t i)
          (here : g.ahead i.val j.val → on t j.val)
          (body : archive.select_loop1_loop1 inst q ⟨lo,hi⟩ sel places t2 s i = archive.select_loop1_loop1 inst q ⟨up,hi⟩ t places t2 p i) :
          ∃ sel' s' o, archive.select_loop1_loop1 inst q ⟨lo,hi⟩ sel places t2 s i = ok (sel',s',o) ∧
            ((o = none ∧ Inv g sel' seen (items s') ∧ (∀ i, on sel i → on sel' i) ∧
              ∀ k, lo.val ≤ k → k < hi.val → ∃ j, g.at_ i.val k = some j ∧ (g.ahead i.val j → on sel' j)) ∨
             (o = some none ∧ ∃ k < g.count i.val, g.at_ i.val k = none)) := by
        obtain ⟨sel',s',o,run,rest⟩ := ih up t p (by omega) h'
        refine ⟨sel',s',o,body.trans run,rest.imp_left fun ⟨e,a,b,d⟩ => ⟨e,a,fun i x => b i (grow i x),fun k x y => ?_⟩⟩
        rcases Nat.eq_or_lt_of_le x with e | e
        · exact ⟨j.val,e ▸ at_,fun z => b _ (here z)⟩
        · exact d k (by omega) y
      cases a with
      | false =>
        refine finish sel s h (fun _ x => x) (fun x => absurd (ahead.mpr x) (by decide)) ?_
        rw [archive.select_loop1_loop1,loop.eq_1]
        simp only [archive.select_loop1_loop1.body,uncurry,step,call,bind_ok,core.option.Try.branch,test,Bool.false_eq_true,ite_false]
        rfl
      | true =>
        cases b with
        | true =>
          refine finish sel s h (fun _ x => x) (fun _ => is.mp rfl) ?_
          rw [archive.select_loop1_loop1,loop.eq_1]
          simp only [archive.select_loop1_loop1.body,uncurry,step,call,bind_ok,core.option.Try.branch,test,read,ite_true]
          rfl
        | false =>
          have off : ¬on sel j.val := fun x => by simpa using is.mpr x
          obtain ⟨t,write,len',marks⟩ := mark sel j (by rw [h.len]; exact hj)
          obtain ⟨p,push,more⟩ := law.push s j (h.room hj off)
          have loaded : Loaded g j.val := .asked (h.sound _ ((h.cover _).mpr ⟨i,List.mem_append_right _ mem,rfl⟩))
            ⟨lo.val,by omega,at_⟩ (ahead.mp rfl)
          refine finish t p (more ▸ h.add hj off loaded len' marks) (fun i x => (marks i).mpr (.inr x))
            (fun _ => (marks _).mpr (.inl rfl)) ?_
          rw [archive.select_loop1_loop1,loop.eq_1]
          simp only [archive.select_loop1_loop1.body,uncurry,step,call,bind_ok,core.option.Try.branch,test,read,write,push,ite_true,
            Bool.false_eq_true,ite_false]
          rfl

/-- Every reference of an owner is to a selected one. -/
def Met (g : Graph) (sel : Slice Bool) (i : Nat) : Prop := ∀ k < g.count i, ∀ j, g.at_ i k = some j → on sel j

theorem references (r : Reads g c q t1 t2 places) (sel : Slice Bool) (len : sel.val.length = g.size) (i hi : Std.Usize)
    (own : i.val < g.size) (count : hi.val = g.count i.val) (all : ∀ k < g.count i.val, ∃ j, g.at_ i.val k = some j) (n : Nat) :
    ∀ lo : Std.Usize, hi.val - lo.val = n → (∀ k < lo.val, ∀ j, g.at_ i.val k = some j → on sel j) →
    (archive.select_loop1_loop0_loop0 q ⟨lo,hi⟩ sel t2 i = ok none ∧ Met g sel i.val) ∨
    (archive.select_loop1_loop0_loop0 q ⟨lo,hi⟩ sel t2 i = ok (some (some false)) ∧ ¬Met g sel i.val) := by
  induction n with
  | zero =>
    intro lo len_ before
    refine .inl ⟨?_,fun k lt => before k (by omega)⟩
    rw [archive.select_loop1_loop0_loop0,loop.eq_1]
    simp only [archive.select_loop1_loop0_loop0.body,uncurry,next_none lo hi (by omega),bind_ok]
  | succ n ih =>
    intro lo len_ before
    have lt : lo.val < hi.val := by omega
    obtain ⟨up,succ,step⟩ := next_some lo hi lt
    obtain ⟨o,call,at_⟩ := r.at_ i lo own (by omega)
    obtain ⟨j',some_⟩ := all lo.val (by omega)
    cases o with
    | none => rw [some_] at at_; simp at at_
    | some j =>
      replace at_ : g.at_ i.val lo.val = some j.val := at_.symm
      obtain ⟨b,read,is⟩ := get sel j (by rw [len]; exact r.inside _ _ _ own (by omega) at_)
      cases b with
      | true =>
        have again : archive.select_loop1_loop0_loop0 q ⟨lo,hi⟩ sel t2 i = archive.select_loop1_loop0_loop0 q ⟨up,hi⟩ sel t2 i := by
          rw [archive.select_loop1_loop0_loop0,loop.eq_1]
          simp only [archive.select_loop1_loop0_loop0.body,uncurry,step,call,bind_ok,core.option.Try.branch,read,ite_true]
          rfl
        rw [again]
        refine ih up (by omega) fun k x j' y => ?_
        rcases Nat.lt_or_ge k lo.val with z | z
        · exact before k z j' y
        · obtain rfl : k = lo.val := by omega
          rw [at_] at y; cases y; exact is.mp rfl
      | false =>
        refine .inr ⟨?_,fun m => by simpa using is.mpr (m lo.val (by omega) _ at_)⟩
        rw [archive.select_loop1_loop0_loop0,loop.eq_1]
        simp only [archive.select_loop1_loop0_loop0.body,uncurry,step,call,bind_ok,core.option.Try.branch,read,
          Bool.false_eq_true,ite_false]

theorem checked (r : Reads g c q t1 t2 places) (sel : Slice Bool) (hi : Std.Usize) (len : hi.val = g.size)
    (len' : sel.val.length = g.size) (all : ∀ i, on sel i → ∀ k < g.count i, ∃ j, g.at_ i k = some j) (n : Nat) :
    ∀ lo : Std.Usize, hi.val - lo.val = n → (∀ i < lo.val, on sel i → Met g sel i) →
    ∃ b, archive.select_loop1_loop0 c q ⟨lo,hi⟩ sel t1 t2 = ok (some b,b) ∧ (b = true ↔ ∀ i, on sel i → Met g sel i) := by
  induction n with
  | zero =>
    intro lo len_ before
    refine ⟨true,?_,by simpa using fun i o => before i (by have := (List.getElem?_eq_some_iff.mp o).1; omega) o⟩
    rw [archive.select_loop1_loop0,loop.eq_1]
    simp only [archive.select_loop1_loop0.body,uncurry,next_none lo hi (by omega),bind_ok]
  | succ n ih =>
    intro lo len_ before
    have lt : lo.val < hi.val := by omega
    have own : lo.val < g.size := by omega
    obtain ⟨up,succ,step⟩ := next_some lo hi lt
    obtain ⟨b,read,is⟩ := get sel lo (by omega)
    have again (body : archive.select_loop1_loop0 c q ⟨lo,hi⟩ sel t1 t2 = archive.select_loop1_loop0 c q ⟨up,hi⟩ sel t1 t2)
        (here : on sel lo.val → Met g sel lo.val) :
        ∃ b, archive.select_loop1_loop0 c q ⟨lo,hi⟩ sel t1 t2 = ok (some b,b) ∧ (b = true ↔ ∀ i, on sel i → Met g sel i) := by
      rw [body]
      refine ih up (by omega) fun i x o => ?_
      rcases Nat.lt_or_ge i lo.val with z | z
      · exact before i z o
      · obtain rfl : i = lo.val := by omega
        exact here o
    cases b with
    | false =>
      refine again ?_ fun o => by simpa using is.mpr o
      have empty : archive.select_loop1_loop0_loop0 q ⟨0#usize,0#usize⟩ sel t2 lo = ok none := by
        rw [archive.select_loop1_loop0_loop0,loop.eq_1]
        simp only [archive.select_loop1_loop0_loop0.body,uncurry,next_none 0#usize 0#usize (by decide),bind_ok]
      rw [archive.select_loop1_loop0,loop.eq_1]
      simp only [archive.select_loop1_loop0.body,uncurry,step,read,bind_ok,Bool.false_eq_true,ite_false,empty]
      rfl
    | true =>
      obtain ⟨m,call,count⟩ := r.count lo own
      rcases references r sel len' lo m own count (all _ (is.mp rfl)) _ 0#usize rfl (fun k h => absurd h (by simp)) with ⟨run,met⟩ | ⟨run,miss⟩
      · refine again ?_ fun _ => met
        rw [archive.select_loop1_loop0,loop.eq_1]
        simp only [archive.select_loop1_loop0.body,uncurry,step,read,bind_ok,ite_true,call,run]
        rfl
      · refine ⟨false,?_,by simpa using ⟨lo.val,is.mp rfl,miss⟩⟩
        rw [archive.select_loop1_loop0,loop.eq_1]
        simp only [archive.select_loop1_loop0.body,uncurry,step,read,bind_ok,ite_true,call,run]

/-- What the relink decides: the loaded set and whether nothing asks for a member that the scan has passed, or that a
reference of a loaded owner has no provider. -/
def Decided (g : Graph) (o : Option Bool) (sel : Slice Bool) : Prop :=
  (o = none ∧ ∃ i k, Loaded g i ∧ k < g.count i ∧ g.at_ i k = none) ∨
  (∃ b, o = some b ∧ sel.val.length = g.size ∧ (∀ i, on sel i ↔ Loaded g i) ∧
    (∀ i, Loaded g i → ∀ k < g.count i, ∃ j, g.at_ i k = some j) ∧
    (b = true ↔ ∀ i j, Loaded g i → g.asks i j → Loaded g j))

theorem drained (law : Lawful inst items) (r : Reads g c q t1 t2 places) (n : Nat) :
    ∀ (sel : Slice Bool) (s : S) (seen : List Std.Usize), g.size - seen.length = n → Inv g sel seen (items s) →
    (∀ i < g.direct, on sel i) →
    (∀ x ∈ seen, ∀ k < g.count x.val, ∃ j, g.at_ x.val k = some j ∧ (g.ahead x.val j → on sel j)) →
    ∃ o sel', archive.select_loop1 inst c q s sel places t1 t2 = ok (o,sel') ∧ Decided g o sel' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro sel s seen size h eager closed
  cases left : items s with
  | nil =>
    obtain ⟨s',pop⟩ := law.stop s left
    have seen_ (i : Nat) (o : on sel i) : ∃ x ∈ seen, x.val = i := by
      obtain ⟨x,m,e⟩ := (h.cover i).mp o; rw [left] at m; exact ⟨x,by simpa using m,e⟩
    have same (i : Nat) : on sel i ↔ Loaded g i := by
      refine ⟨h.sound i,fun l => ?_⟩
      induction l with
      | direct lt => exact eager _ lt
      | asked _ ask ahead on_ =>
        obtain ⟨k,lt,at_⟩ := ask
        obtain ⟨x,m,rfl⟩ := seen_ _ on_
        obtain ⟨j,at',go⟩ := closed x m k lt
        rw [at_] at at'; cases at'; exact go ahead
    have all (i : Nat) (o : on sel i) (k : Nat) (lt : k < g.count i) : ∃ j, g.at_ i k = some j := by
      obtain ⟨x,m,rfl⟩ := seen_ i o
      obtain ⟨j,at_,_⟩ := closed x m k lt
      exact ⟨j,at_⟩
    have met : (∀ i, on sel i → Met g sel i) ↔ ∀ i j, Loaded g i → g.asks i j → Loaded g j := by
      constructor
      · rintro a i j l ⟨k,lt,at_⟩; exact (same j).mp (a i ((same i).mpr l) k lt j at_)
      · intro a i o k lt j at_; exact (same j).mpr (a i j ((same i).mp o) ⟨k,lt,at_⟩)
    cases place : places with
    | none =>
      refine ⟨some true,sel,?_,.inr ⟨true,rfl,h.len,same,fun i l => all i ((same i).mpr l),?_⟩⟩
      · rw [archive.select_loop1,loop.eq_1]
        simp [archive.select_loop1.body,uncurry,pop,core.option.Option.is_some]
      · exact iff_of_true rfl fun i j l ask => .asked l ask fun p x => by rw [r.none_ place] at x; cases x
    | some places' =>
      obtain ⟨b,run,is⟩ := checked r sel (Slice.len sel) (by simp [h.len]) h.len all _ 0#usize rfl (fun i x => absurd x (by simp))
      refine ⟨some b,sel,?_,.inr ⟨b,rfl,h.len,same,fun i l => all i ((same i).mpr l),is.trans met⟩⟩
      rw [archive.select_loop1,loop.eq_1]
      simp only [archive.select_loop1.body,uncurry,pop,bind_ok,core.option.Option.is_some,Option.isSome_some,ite_true,run]
      cases b <;> simp
  | cons x xs =>
    obtain ⟨s',pop,rest⟩ := law.pop s x xs left
    rw [left] at h
    have moved : (xs ++ (x :: seen)).Perm (x :: xs ++ seen) := List.perm_middle
    have next : Inv g sel (x :: seen) (items s') := by
      rw [rest]
      exact ⟨h.len,h.sound,moved.nodup_iff.mpr h.nodup,fun y m => h.inside y (moved.mem_iff.mp m),
        fun i => (h.cover i).trans (exists_congr fun y => and_congr_left fun _ => moved.mem_iff.symm)⟩
    have own : x.val < g.size := h.inside x (by simp)
    have bound := few (n := g.size) (xs := x :: seen) (List.Nodup.of_append_right next.nodup)
      (fun y m => next.inside y (List.mem_append_right _ m))
    simp only [List.length_cons] at bound
    obtain ⟨m,call,count⟩ := r.count x own
    obtain ⟨sel',s'',o,run,(⟨rfl,h',grow,all⟩ | ⟨rfl,k,lt,at_⟩)⟩ := visit law r x m count (x :: seen) (by simp) _ 0#usize sel s' rfl next
    · obtain ⟨o,out,run',is⟩ := ih (g.size - (seen.length + 1)) (by omega) sel' s'' (x :: seen) rfl h'
        (fun i lt => grow i (eager i lt)) (by
          intro y m k lt
          rcases List.mem_cons.mp m with rfl | m
          · exact all k (by simp) (by omega)
          · obtain ⟨j,at_,go⟩ := closed y m k lt
            exact ⟨j,at_,fun z => grow j (go z)⟩)
      refine ⟨o,out,?_,is⟩
      rw [archive.select_loop1,loop.eq_1]
      simp only [archive.select_loop1.body,uncurry,pop,bind_ok,call,run]
      exact run'
    · refine ⟨none,sel',?_,.inl ⟨rfl,x.val,k,h.sound _ ((h.cover _).mpr ⟨x,by simp,rfl⟩),lt,at_⟩⟩
      rw [archive.select_loop1,loop.eq_1]
      simp only [archive.select_loop1.body,uncurry,pop,bind_ok,call,run]

/-- `select` finds the loaded owners, for any stack that keeps what is pushed. -/
theorem select_exact (law : Lawful inst items) (r : Reads g c q t1 t2 places) (direct : Std.Usize) (dir : direct.val = g.direct)
    (sel : Slice Bool) (len : sel.val.length = g.size) (clear : ∀ i, ¬on sel i) :
    ∃ o sel', archive.select inst c q direct sel places t1 t2 = ok (o,sel') ∧ Decided g o sel' := by
  obtain ⟨s,new,empty⟩ := law.empty
  have start : Inv g sel [] (items s) := by
    rw [empty]; exact ⟨len,fun i o => absurd o (clear i),by simp,by simp,fun i => by simp [clear i]⟩
  obtain ⟨sel',s',run,h,_,all⟩ := eager law direct dir r.direct _ 0#usize sel s rfl start
  obtain ⟨o,out,run',is⟩ := drained law r _ sel' s' [] rfl h (fun i lt => all i (by simp) (by omega)) (by simp)
  refine ⟨o,out,?_,is⟩
  simp only [archive.select,new,bind_ok,run,uncurry]
  exact run'

end

/-! The assumptions hold together: one object and two members, each but the last with a reference to the next. The callbacks
fail for an owner or a reference that does not exist, as Bald's do. -/
namespace Example

def graph : Graph := ⟨3,1,fun i => if i < 2 then 1 else 0,fun i _ => some (i + 1),none⟩
def push (s : List Std.Usize) (x : Std.Usize) : Result (List Std.Usize) := ok (x :: s)
def pop : List Std.Usize → Result (Option Std.Usize × List Std.Usize)
  | [] => ok (none,[])
  | x :: xs => ok (some x,xs)
def stack : bald_gc_edges.walk.Stack (List Std.Usize) Std.Usize := ⟨⟨ok []⟩,push,pop⟩
def callback {A B : Type} (f : A → Result B) : core.ops.function.Fn Unit A B := ⟨⟨⟨fun _ a => f a⟩,fun _ a => do let b ← f a; ok (b,())⟩,fun _ a => f a⟩
def count (i : Std.Usize) : Result Std.Usize := if i.val < 2 then ok 1#usize else if i.val < 3 then ok 0#usize else fail .panic
def provider (p : Std.Usize × Std.Usize) : Result (Option Std.Usize) :=
  if p.1.val < 2 ∧ p.2.val < 1 then do let n ← p.1 + 1#usize; ok (some n) else fail .panic

theorem lawful : Lawful stack id where
  empty := ⟨_,rfl,rfl⟩
  push _ _ _ := ⟨_,rfl,rfl⟩
  stop s h := by subst h; exact ⟨_,rfl⟩
  pop s _ _ h := by subst h; exact ⟨_,rfl,rfl⟩

theorem reads : Reads graph (callback count) (callback provider) () () none where
  count i h := by
    have h : i.val < 3 := h
    by_cases low : i.val ≤ 1 <;> simp [callback,count,graph,low,h]
  at_ i k h m := by
    have h : i.val < 3 := h
    have m : k.val < if i.val < 2 then 1 else 0 := m
    split at m
    · rename_i low
      obtain ⟨n,run,is⟩ := Straight.result (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      refine ⟨some n,?_,by simp [graph,is]⟩
      have low : i.val ≤ 1 := by omega
      simp [callback,provider,low,Nat.lt_one_iff.mp m,run]
    · omega
  inside i k j h m a := by
    have m : k < if i < 2 then 1 else 0 := m
    have a : i + 1 = j := Option.some.inj a
    change j < 3
    split at m <;> omega
  direct := by decide
  none_ _ := rfl
  some_ _ h := by cases h

example : ∃ sel, archive.select stack (callback count) (callback provider) 1#usize
    (.from [false,false,false] (by simp; scalar_tac)) none () () = ok (some true,sel) ∧ on sel 2 := by
  have clear : ∀ i, ¬on (.from [false,false,false] (by simp; scalar_tac)) i := by
    intro i h; simp only [on,Slice.from_val] at h
    match i with
    | 0 | 1 | 2 => simp at h
    | _ + 3 => simp at h
  obtain ⟨o,sel,run,is⟩ := select_exact lawful reads 1#usize rfl _ (by simp [graph]) clear
  have free (i j : Nat) : graph.ahead i j := fun p h => by cases h
  have one : Loaded graph 1 := .asked (.direct (by decide : 0 < 1)) ⟨0,by decide,rfl⟩ (free _ _)
  have two : Loaded graph 2 := .asked one ⟨0,by decide,rfl⟩ (free _ _)
  rcases is with ⟨_,i,k,_,_,h⟩ | ⟨b,rfl,_,same,_,done⟩
  · cases h
  · rw [done.mpr fun i j from_ asks => .asked from_ asks (free _ _)] at run
    exact ⟨sel,run,(same 2).mpr two⟩

end Example

#print axioms loaded_scan
#print axioms select_exact

end ArchiveSelect
