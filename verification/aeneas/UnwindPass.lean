import GcMark
import Straight
import LoopRounds
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Basic

/-! Unwind records keep the dependents of a live function. One pass over a group's records marks and
expands what they newly keep, and passes repeat until one changes nothing. -/
open Aeneas Aeneas.Std Result
open bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind
open bald_input_types (InputSectionId)
namespace UnwindPass
variable {M : Type}

abbrev Id := InputSectionId

/-- The dependents of one record: a part of the group's list. -/
def of (group : ArmedFdeGroup) (fde : Fde) : List Id :=
  (group.lsdas.val.drop fde.lsda_start.val).take fde.lsda_len.val

/-- A function of the group, and a section which stays alive with it. -/
def Keeps (group : ArmedFdeGroup) (a b : Id) : Prop := ∃ fde ∈ group.fdes.val, fde.func = a ∧ b ∈ of group fde

/-- The group's records lie inside its list, as arming makes them. -/
def Fits (group : ArmedFdeGroup) : Prop :=
  ∀ fde ∈ group.fdes.val, fde.lsda_start.val + fde.lsda_len.val ≤ group.lsdas.val.length

/-- `b` is reached from `a` through steps of `R`. -/
abbrev Reach (R : Id → Id → Prop) : Id → Id → Prop := Relation.ReflTransGen R

/-- What the caller does to the marks `m`, where `held m` is the set of live sections and `calls m` lists the
expanded ones. An expansion marks only sections that its section reaches along the ordinary edges `follows`. -/
structure Contract (marks : Marks M) (held : M → Set Id) (calls : M → List Id) (follows : Id → Id → Prop) : Prop where
  live : ∀ m a, ∃ b, marks.live m a = ok b ∧ (b = true ↔ a ∈ held m)
  mark : ∀ m a b, ∃ new m', marks.mark m a b = ok (new,m') ∧ (new = true ↔ b ∉ held m) ∧ held m' = insert b (held m) ∧
    calls m' = calls m
  expand : ∀ m a found, ∃ m' found', marks.expand m a found = ok (m',found') ∧ held m ⊆ held m' ∧
    (∀ n ∈ held m', n ∈ held m ∨ Reach follows a n) ∧ calls m' = calls m ++ [a]

variable {marks : Marks M} {held : M → Set Id} {calls : M → List Id} {follows : Id → Id → Prop}

/-- What part of a pass has done to the marks. `R` holds the edges that it may use. -/
structure Grown (held : M → Set Id) (calls : M → List Id) (R : Id → Id → Prop) (m m' : M) (flag flag' : Bool) : Prop where
  grows : held m ⊆ held m'
  reached : ∀ n ∈ held m', ∃ a ∈ held m, Reach R a n
  sticky : flag = true → flag' = true
  /-- The flag was raised exactly if some section was newly marked. -/
  same : flag' = false → held m' = held m ∧ calls m' = calls m
  more : flag = false → flag' = true → ∃ n ∈ held m', n ∉ held m
  /-- The new calls are for distinct sections that were not marked before. -/
  log : ∃ new, calls m' = calls m ++ new ∧ new.Nodup ∧ ∀ n ∈ new, n ∉ held m ∧ n ∈ held m'

theorem Grown.refl (R : Id → Id → Prop) (m : M) (flag : Bool) : Grown held calls R m m flag flag :=
  ⟨fun _ h => h,fun n h => ⟨n,h,.refl⟩,fun h => h,fun _ => ⟨rfl,rfl⟩,fun a b => by simp [a] at b,
    [],by simp,.nil,by simp⟩

theorem Grown.trans {R : Id → Id → Prop} {a b c : M} {f g h : Bool} (x : Grown held calls R a b f g)
    (y : Grown held calls R b c g h) : Grown held calls R a c f h := by
  refine ⟨x.grows.trans y.grows,fun n hn => ?_,fun e => y.sticky (x.sticky e),fun e => ?_,fun e e' => ?_,?_⟩
  · obtain ⟨p,hp,path⟩ := y.reached n hn
    obtain ⟨q,hq,first⟩ := x.reached p hp
    exact ⟨q,hq,first.trans path⟩
  · have e1 : g = false := by cases g with | false => rfl | true => simp [y.sticky rfl] at e
    obtain ⟨h1,c1⟩ := y.same e
    obtain ⟨h2,c2⟩ := x.same e1
    exact ⟨h1.trans h2,c1.trans c2⟩
  · cases eg : g with
    | true =>
      obtain ⟨n,hn,new⟩ := x.more e eg
      exact ⟨n,y.grows hn,new⟩
    | false =>
      obtain ⟨n,hn,new⟩ := y.more eg e'
      exact ⟨n,hn,fun old => new (x.grows old)⟩
  · obtain ⟨p,cp,dp,mp⟩ := x.log
    obtain ⟨q,cq,dq,mq⟩ := y.log
    refine ⟨p ++ q,by rw [cq,cp,List.append_assoc],?_,fun n hn => ?_⟩
    · exact List.nodup_append.mpr ⟨dp,dq,fun a ha b hb e => (mq b hb).1 (e ▸ (mp a ha).2)⟩
    · rcases List.mem_append.mp hn with hn | hn
      · exact ⟨(mp n hn).1,y.grows (mp n hn).2⟩
      · exact ⟨fun old => (mq n hn).1 (x.grows old),(mq n hn).2⟩

/-- Marking the dependents of one live function. -/
private theorem targets (c : Contract marks held calls follows) (R : Id → Id → Prop) (func : Id)
    (ordinary : ∀ a b, follows a b → R a b) (ts : Slice Id) :
    ∀ (rest : List Id) (i : Nat) (m : M) (found : alloc.vec.Vec Id) (flag : Bool), ts.val.drop i = rest →
      func ∈ held m → (∀ t ∈ rest, R func t) →
      ∃ m' found' flag', loop (fun (iter,m,found,flag) => expand_live_dependents_loop0_loop0.body marks func iter m found flag)
          (⟨ts,i⟩,m,found,flag) = ok (m',found',flag') ∧ Grown held calls R m m' flag flag' ∧ ∀ t ∈ rest, t ∈ held m' := by
  intro rest
  induction rest with
  | nil =>
    intro i m found flag at_ _ _
    refine ⟨m,found,flag,LoopRounds.last ?_,.refl R m flag,by simp⟩
    simp [expand_live_dependents_loop0_loop0.body,LoopRounds.noItem ts i at_]
  | cons t rest ih =>
    intro i m found flag at_ alive edges
    obtain ⟨next,at_,mem⟩ := LoopRounds.item ts i _ _ at_
    obtain ⟨new,m1,run1,isnew,held1,calls1⟩ := c.mark m func t
    have edge := edges t (by simp)
    have through : ∀ n ∈ held m1, ∃ a ∈ held m, Reach R a n := by
      rw [held1]
      rintro n (rfl | old)
      · exact ⟨func,alive,.single edge⟩
      · exact ⟨n,old,.refl⟩
    cases new with
    | true =>
      have fresh := isnew.mp rfl
      obtain ⟨m2,found2,run2,grows2,reach2,calls2⟩ := c.expand m1 t found
      have step : Grown held calls R m m2 flag true := by
        have here : t ∈ held m2 := grows2 (by rw [held1]; exact .inl rfl)
        refine ⟨fun n h => grows2 (by rw [held1]; exact .inr h),fun n hn => ?_,fun _ => rfl,by simp,fun _ _ => ⟨t,here,fresh⟩,
          [t],by rw [calls2,calls1],by simp,by simpa using ⟨fresh,here⟩⟩
        rcases reach2 n hn with old | path
        · exact through n old
        · exact ⟨func,alive,(Relation.ReflTransGen.single edge).trans (Relation.ReflTransGen.mono ordinary _ _ path)⟩
      obtain ⟨m',found',flag',run,grown,all⟩ := ih (i+1) m2 found2 true at_ (step.grows alive)
        fun t ht => edges t (List.mem_cons_of_mem _ ht)
      refine ⟨m',found',flag',(LoopRounds.more ?_).trans run,step.trans grown,?_⟩
      · simp [expand_live_dependents_loop0_loop0.body,next,run1,run2]
      · rintro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact grown.grows (grows2 (by rw [held1]; exact .inl rfl))
        · exact all u hu
    | false =>
      have old : t ∈ held m := by by_contra h; simpa using isnew.mpr h
      have same : held m1 = held m := by rw [held1]; exact Set.insert_eq_of_mem old
      have step : Grown held calls R m m1 flag flag := by
        refine ⟨same ▸ fun _ h => h,through,fun h => h,fun _ => ⟨same,calls1⟩,fun a b => by simp [a] at b,
          [],by simp [calls1],by simp,by simp⟩
      obtain ⟨m',found',flag',run,grown,all⟩ := ih (i+1) m1 found flag at_ (step.grows alive)
        fun t ht => edges t (List.mem_cons_of_mem _ ht)
      refine ⟨m',found',flag',(LoopRounds.more ?_).trans run,step.trans grown,?_⟩
      · simp [expand_live_dependents_loop0_loop0.body,next,run1]
      · rintro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact grown.grows (by rw [same]; exact old)
        · exact all u hu

set_option linter.unusedSimpArgs false in
theorem dependents_exact (group : ArmedFdeGroup) (fde : Fde)
    (fits : fde.lsda_start.val + fde.lsda_len.val ≤ group.lsdas.val.length) :
    ∃ s, dependents group fde = ok s ∧ s.val = of group fde := by
  have v1 : (UScalar.cast .Usize fde.lsda_start).val = fde.lsda_start.val := U32.cast_Usize_val_eq _
  have v2 : (UScalar.cast .Usize fde.lsda_len).val = fde.lsda_len.val := U32.cast_Usize_val_eq _
  have cap := group.lsdas.property
  obtain ⟨stop,sum,wrapped,is⟩ := Straight.plusSize (UScalar.cast .Usize fde.lsda_start) (UScalar.cast .Usize fde.lsda_len)
    (by rw [v1,v2]; omega)
  rw [v1,v2] at is
  have inside : fde.lsda_start.val ≤ stop.val ∧ stop.val ≤ group.lsdas.val.length := by omega
  unfold dependents
  simp only [lift,bind_ok,sum,wrapped]
  have first : UScalar.cast .Usize fde.lsda_start ≤ stop := by change (UScalar.cast .Usize fde.lsda_start).val ≤ stop.val; omega
  have last : stop.val ≤ group.lsdas.slice.val.length := inside.2
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice.index,v1,first,last,and_self,ite_true]
  refine ⟨_,rfl,?_⟩
  rw [Slice.from_val,List.slice,is,of,Nat.add_sub_cancel_left]
  rfl

/-- The records from one position on. -/
private theorem records (c : Contract marks held calls follows) (group : ArmedFdeGroup) (fits : Fits group) (fdes : Slice Fde)
    (same : fdes.val = group.fdes.val) :
    ∀ (rest : List Fde) (i : Nat) (m : M) (found : alloc.vec.Vec Id) (flag : Bool), fdes.val.drop i = rest →
      ∃ m' found' flag', loop (fun (iter,m,found,flag) => expand_live_dependents_loop0.body marks group.fdes group.lsdas iter m found flag)
          (⟨fdes,i⟩,m,found,flag) = ok (m',found',flag') ∧
        Grown held calls (fun a b => Keeps group a b ∨ follows a b) m m' flag flag' ∧
        (flag' = false → ∀ fde ∈ rest, fde.func ∈ held m → ∀ t ∈ of group fde, t ∈ held m) := by
  intro rest
  induction rest with
  | nil =>
    intro i m found flag at_
    refine ⟨m,found,flag,LoopRounds.last ?_,.refl _ m flag,by simp⟩
    simp [expand_live_dependents_loop0.body,LoopRounds.noItem fdes i at_]
  | cons fde rest ih =>
    intro i m found flag at_
    have here : fde ∈ group.fdes.val := by
      rw [← same]; exact List.mem_of_mem_drop (at_ ▸ List.mem_cons_self)
    obtain ⟨next,at_,mem⟩ := LoopRounds.item fdes i _ _ at_
    obtain ⟨b,asked,is⟩ := c.live m fde.func
    cases b with
    | false =>
      obtain ⟨m',found',flag',run,grown,all⟩ := ih (i+1) m found flag at_
      refine ⟨m',found',flag',(LoopRounds.more ?_).trans run,grown,fun e f hf alive => ?_⟩
      · simp [expand_live_dependents_loop0.body,next,asked]
      · rcases List.mem_cons.mp hf with rfl | hf
        · simpa using is.mpr alive
        · exact all e f hf alive
    | true =>
      have alive := is.mp rfl
      obtain ⟨ts,slice,are⟩ := dependents_exact group fde (fits fde here)
      obtain ⟨m1,found1,flag1,run1,grown1,all1⟩ := targets c (fun a b => Keeps group a b ∨ follows a b) fde.func
        (fun _ _ => .inr) ts (of group fde) 0 m found flag (by simpa using are) alive fun t ht => .inl ⟨fde,here,rfl,ht⟩
      obtain ⟨m',found',flag',run,grown,all⟩ := ih (i+1) m1 found1 flag1 at_
      refine ⟨m',found',flag',(LoopRounds.more ?_).trans run,grown1.trans grown,fun e f hf alive => ?_⟩
      · simp [expand_live_dependents_loop0.body,next,asked,slice,
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,expand_live_dependents_loop0_loop0,
          run1]
      · have low : flag1 = false := by cases h : flag1 with | false => rfl | true => simp [grown.sticky h] at e
        have still := (grown1.same low).1
        rcases List.mem_cons.mp hf with rfl | hf
        · exact fun t ht => still ▸ all1 t ht
        · exact fun t ht => still ▸ all e f hf (still ▸ alive) t ht

/-- One pass marks only what the live sections reach, and calls `expand` once for each section that a record newly keeps.
It reports a change exactly if it marked something. Without one, every dependent of a live function was already live. -/
theorem one_pass (c : Contract marks held calls follows) (group : ArmedFdeGroup) (fits : Fits group) (m : M) :
    ∃ found changed m', expand_live_dependents marks group m = ok ((found,changed),m') ∧
      Grown held calls (fun a b => Keeps group a b ∨ follows a b) m m' false changed ∧
      (changed = false → ∀ a b, Keeps group a b → a ∈ held m → b ∈ held m) := by
  obtain ⟨m',found,changed,run,grown,all⟩ := records c group fits (alloc.vec.Vec.deref group.fdes) (by simp [alloc.vec.Vec.deref])
    group.fdes.val 0 m (alloc.vec.Vec.new Id) false (by simp [alloc.vec.Vec.deref])
  refine ⟨found,changed,m',?_,grown,?_⟩
  · simp only [expand_live_dependents,alloc.vec.IntoIteratorSharedVec.into_iter,expand_live_dependents_loop0,core.slice.Slice.iter,bind_ok]
    rw [show loop _ _ = _ from run]
    simp
  · rintro e a b ⟨fde,mem,rfl,hb⟩ alive
    exact all e fde mem alive b hb

/-- Passes and ordinary expansions, in any order, that end with an unchanged pass and no ordinary edge left to follow
mark exactly what the first live sections reach. -/
theorem fixpoint (group : ArmedFdeGroup) (follows : Id → Id → Prop) (start final : Set Id)
    (steps : Relation.ReflTransGen (fun s t => s ⊆ t ∧ ∀ n ∈ t, ∃ a ∈ s, Reach (fun a b => Keeps group a b ∨ follows a b) a n) start final)
    (quiet : ∀ a b, Keeps group a b → a ∈ final → b ∈ final) (drained : ∀ a b, follows a b → a ∈ final → b ∈ final) :
    final = {n | ∃ a ∈ start, Reach (fun a b => Keeps group a b ∨ follows a b) a n} := by
  have grown : start ⊆ final ∧ ∀ n ∈ final, ∃ a ∈ start, Reach (fun a b => Keeps group a b ∨ follows a b) a n := by
    clear quiet drained
    induction steps with
    | refl => exact ⟨fun _ h => h,fun n h => ⟨n,h,.refl⟩⟩
    | tail _ step ih =>
      refine ⟨ih.1.trans step.1,fun n hn => ?_⟩
      obtain ⟨a,ha,path⟩ := step.2 n hn
      obtain ⟨b,hb,first⟩ := ih.2 a ha
      exact ⟨b,hb,first.trans path⟩
  ext n
  refine ⟨grown.2 n,?_⟩
  rintro ⟨a,ha,path⟩
  induction path with
  | refl => exact grown.1 ha
  | tail _ step ih => exact step.elim (fun h => quiet _ _ h ih) (fun h => drained _ _ h ih)

#print axioms one_pass
#print axioms fixpoint
end UnwindPass
