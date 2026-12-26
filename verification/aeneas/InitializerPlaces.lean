import ElfReplaceOwn
import YieldLoop

/-! Initializer sections go to old places of their object, and no two to one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_own
open PartialLoop (Gives)
namespace InitializerPlaces
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Sec := bald_elf_replace_elf.Section
/-- An old place: its priority, address and size. -/
abbrev Was := Std.U64 × Std.U64 × Std.U64
/-- A section: its priority and its number. -/
abbrev Now := Std.U64 × Std.Usize

/-- The strict order of the old places. -/
def before3 (a b : Was) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ (a.2.1.val < b.2.1.val ∨ a.2.1.val = b.2.1.val ∧ a.2.2.val < b.2.2.val))
def before2 (a b : Now) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

private theorem order3 : core.slice.Slice.SortOrder (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64 core.cmp.OrdU64) before3 := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,c⟩ ⟨x,y,z⟩
    have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
    show core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdTriple.partial_cmp core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst
      core.cmp.OrdU64.partialOrdInst) (a,b,c) (x,y,z) = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdTriple.partial_cmp,core.tuple.PartialOrdPair.partial_cmp,before3,liftFun2,lift,part,bind_ok,bind_tc_ok]
    rcases Nat.lt_trichotomy a.val x.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy b.val y.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · rcases Nat.lt_trichotomy c.val z.val with m | m | m
        · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,Nat.compare_eq_lt.mpr m,h,k,m]
        · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,Nat.compare_eq_eq.mpr m,h,k,m]
        · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,Nat.compare_eq_gt.mpr m,h,k,show ¬ c.val < z.val by omega]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ b.val < y.val by omega,show ¬ b.val = y.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < x.val by omega,show ¬ a.val = x.val by omega]
  · intro a b h; simp only [before3,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [before3,decide_eq_false_iff_not] at *; omega

private theorem order2 : core.slice.Slice.SortOrder (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdUsize) before2 := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩
    have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
    have part' (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    show core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU64.partialOrdInst core.cmp.OrdUsize.partialOrdInst)
      (a,b) (x,y) = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,before2,liftFun2,lift,part,part',bind_ok,bind_tc_ok]
    rcases Nat.lt_trichotomy a.val x.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy b.val y.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ b.val < y.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < x.val by omega,show ¬ a.val = x.val by omega]
  · intro a b h; simp only [before2,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [before2,decide_eq_false_iff_not] at *; omega

/-- The section `w` has the size of the old place `o` and may be there. -/
def Fit (sections : Slice Sec) (o : Was) (w : Now) : Prop := ∃ s, sections.val[w.2.val]? = some s ∧ s.size = o.2.2 ∧ max s.align.val 1 ∣ o.2.1.val

/-- The old places in question are some of the ranges that the object had. -/
theorem old_exact (priorities : Slice (Std.U64 × Std.U64)) (start stop : Std.U64) (replaced : Slice (Std.U64 × Std.U64 × Bool)) :
    Gives (array_slots_loop0 ⟨replaced,0⟩ priorities start stop (alloc.vec.Vec.new _)) fun old =>
      (old.val.map fun o => (o.2.1,o.2.2)).Sublist (replaced.val.map fun r => (r.1,r.2.1)) := by
  unfold array_slots_loop0
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofSlice replaced 0) (fun i (a : alloc.vec.Vec Was) => (i,a))
    (fun before (a : alloc.vec.Vec Was) => (a.val.map fun o => (o.2.1,o.2.2)).Sublist (before.map fun r => (r.1,r.2.1))) ?_ ?_ (by simp)
  · rintro i j ⟨at_,size,x⟩ old before next _ so
    unfold array_slots_loop0.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    have keep : (old.val.map fun o => (o.2.1,o.2.2)).Sublist ((before ++ [(at_,size,x)]).map fun r => (r.1,r.2.1)) := by
      rw [List.map_append]; exact so.trans (List.sublist_append_left _ _)
    change Gives (if (size != 0#u64) = true then _ else _) _
    split
    · split
      · refine Gives.step fun _ _ => ?_
        split
        · refine Gives.step fun p _ => Gives.step fun old1 push => Gives.ret ⟨_,rfl,?_⟩
          have push := PartialLoop.pushed _ push
          rw [push,List.map_append,List.map_append]
          exact so.append (List.Sublist.refl _)
        · exact Gives.ret ⟨_,rfl,keep⟩
      · exact Gives.ret ⟨_,rfl,keep⟩
    · exact Gives.ret ⟨_,rfl,keep⟩
  · rintro i j old stop so
    unfold array_slots_loop0.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (stop.symm.trans got)
    exact Gives.ret (by simpa using so)

/-- The sections in question are the object's own of this kind, each once. -/
theorem own_exact (object : bald_elf_replace_object.Object) (h v1 o i v2 v3 v4 v5 i1 kind) (kept) (plain : Slice Std.U8) (v) (sections : Slice Sec) :
    Gives (array_slots_loop1 object ⟨⟨sections,0⟩,0#usize⟩ h v v1 o i v2 v3 v4 v5 i1 kind kept plain (alloc.vec.Vec.new _)) fun own =>
      (own.val.map fun w => w.2.val).Nodup ∧ ∀ w ∈ own.val, ∃ s, sections.val[w.2.val]? = some s ∧ s.kind = kind ∧ s.size.val ≠ 0 := by
  unfold array_slots_loop1
  obtain ⟨xs,yields,are,numbers⟩ := YieldLoop.numbered_at sections
  refine YieldLoop.ordered yields (fun i (a : alloc.vec.Vec Now) => (i,a))
    (fun before (a : alloc.vec.Vec Now) => ((a.val.map fun w => w.2.val).Nodup ∧ ∀ w ∈ a.val, ∃ s, sections.val[w.2.val]? = some s ∧ s.kind = kind ∧ s.size.val ≠ 0) ∧
      ∀ w ∈ a.val, w.2.val < before.length) ?_ ?_ (by simp)
  · rintro i j ⟨n,s⟩ own before rest next whole ⟨⟨once,each⟩,low⟩
    have place : n.val = before.length := numbers before _ rest whole
    have there : sections.val[n.val]? = some s := by
      rw [← are,← whole,List.map_append,List.getElem?_append_right (by simp [place])]; simp [place]
    unfold array_slots_loop1.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    have keep : ((own.val.map fun w => w.2.val).Nodup ∧ ∀ w ∈ own.val, ∃ s, sections.val[w.2.val]? = some s ∧ s.kind = kind ∧ s.size.val ≠ 0) ∧
        ∀ w ∈ own.val, w.2.val < (before ++ [(n,s)]).length := ⟨⟨once,each⟩,fun w m => by have := low w m; simp; omega⟩
    change Gives (if s.kind = kind then _ else _) _
    split
    case isFalse => exact Gives.ret ⟨_,rfl,keep⟩
    rename_i is
    split
    case isFalse => exact Gives.ret ⟨_,rfl,keep⟩
    rename_i some_
    have some_ : s.size.val ≠ 0 := fun e => by
      have : s.size = 0#u64 := UScalar.eq_of_val_eq e
      simp [this] at some_
    refine Gives.step fun b _ => ?_
    split
    case isFalse => exact Gives.ret ⟨_,rfl,keep⟩
    refine Gives.step fun _ _ => Gives.step fun p _ => Gives.step fun own1 push => Gives.ret ⟨_,rfl,?_⟩
    have push := PartialLoop.pushed _ push
    rw [push]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨once,by simp,?_⟩
      intro a m b m' e
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp m
      have := low w mem
      simp at m'
      omega
    · intro w m
      rcases List.mem_append.mp m with m | m
      · exact each w m
      · obtain rfl := List.mem_singleton.mp m; exact ⟨s,there,is,some_⟩
    · intro w m
      rcases List.mem_append.mp m with m | m
      · have := low w m; simp; omega
      · obtain rfl := List.mem_singleton.mp m; simp; omega
  · rintro i j own stop ⟨known,_⟩
    unfold array_slots_loop1.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (stop.symm.trans got)
    exact Gives.ret known

private theorem zipped {A B I J : Type} {it : core.iter.traits.iterator.Iterator I A} {jt : core.iter.traits.iterator.Iterator J B} {i j xs ys}
    (all : it.Yields i xs) : jt.Yields j ys → xs.length = ys.length →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction all generalizing j ys with
  | @nil s t stop =>
    intro _ _
    exact .nil (t := ⟨t,j⟩) (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop])
  | cons step _ ih =>
    intro other count
    cases other with
    | nil _ => simp at count
    | cons next rest =>
      exact .cons (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,next])
        (ih rest (by simpa using count))

private theorem all_known {I T F : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (yields : it.Yields i xs)
    (pred : core.ops.function.FnMut F T Bool) (p : F) (P : T → Prop) (call : ∀ x ∈ xs, Gives (pred.call_mut p x) fun r => r.2 = p ∧ (r.1 = true → P x)) :
    Gives (core.iter.traits.iterator.Iterator.all.default it pred i p) fun r => r.1 = true → ∀ x ∈ xs, P x := by
  unfold core.iter.traits.iterator.Iterator.all.default core.iter.traits.iterator.Iterator.find.default
  refine Gives.step fun ⟨bad,rest⟩ ran => Gives.ret ?_
  revert ran
  suffices Gives (loop _ (i,p)) fun r : Option T × I => r.1 = none → ∀ x ∈ xs, P x from fun ran h => this _ ran (by simpa using h)
  refine YieldLoop.along yields (fun i (q : F) => (i,q)) (fun before q => q = p ∧ ∀ x ∈ before, P x) ?_ ?_ ⟨rfl,by simp⟩
  · rintro i j x q before next mem ⟨rfl,so⟩
    simp only [next,bind_ok]
    refine Gives.step fun ⟨yes,q'⟩ ask => ?_
    simp only [core.ops.function.FnMut.negate] at ask
    obtain ⟨⟨b,q''⟩,ran,is⟩ := PartialLoop.bound ask
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value is)
    obtain ⟨same,good⟩ := call x mem _ ran
    dsimp only at same good
    subst same
    cases b with
    | true =>
      refine Gives.ret ⟨_,rfl,rfl,fun y m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact so y m
      · obtain rfl := List.mem_singleton.mp m; exact good rfl
    | false => exact Gives.ret (by simp)
  · rintro i j q stop ⟨rfl,so⟩
    simp only [stop,bind_ok]
    exact Gives.ret fun _ => so

/-- `in_turn` gives all of the sections places, each one that suits it, or none. -/
theorem turn_exact (old : Slice Was) (own : Slice Now) (sections : Slice Sec) (start stop : Std.U64) (slots : alloc.vec.Vec Now)
    (short : ∀ o ∈ old.val, o.2.1.val + o.2.2.val < 2^64) :
    Gives (in_turn old own sections (start,stop) slots) fun r => ∃ pairs : List (Was × Now), r.2.val = slots.val ++ pairs.map (fun p => (p.1.2.1,p.2.2)) ∧
      (pairs = [] ∨ pairs = old.val.zip own.val ∧ old.val.length = own.val.length) ∧ ∀ p ∈ pairs, Fit sections p.1 p.2 ∧ start.val ≤ p.1.2.1.val ∧
        p.1.2.1.val + p.1.2.2.val ≤ stop.val := by
  unfold in_turn
  dsimp only
  split
  · exact Gives.ret ⟨[],by simp,.inl rfl,by simp⟩
  rename_i same
  have same : old.val.length = own.val.length := by
    simpa using same
  have both := zipped (core.iter.traits.iterator.Iterator.Yields.ofSlice old 0) (core.iter.traits.iterator.Iterator.Yields.ofSlice own 0) (by simp [same])
  simp only [List.drop_zero] at both
  have zip : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.U64 × Std.U64))
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (Std.U64 × Std.Usize)) ⟨old,0⟩ own = ok ⟨⟨old,0⟩,⟨own,0⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter]
  simp only [core.slice.Slice.iter,bind_ok,zip]
  refine Gives.step fun ⟨b,_⟩ asked => ?_
  have known := all_known both _ _ (fun p : Was × Now => Fit sections p.1 p.2 ∧ start.val ≤ p.1.2.1.val ∧ p.1.2.1.val + p.1.2.2.val ≤ stop.val) (by
    rintro ⟨⟨was,at_,size⟩,⟨now,n⟩⟩ mem
    have small : at_.val + size.val < 2^64 := short _ (List.of_mem_zip mem).1
    refine Gives.step fun c ran => Gives.ret ⟨rfl,?_⟩
    revert ran; revert c
    unfold in_turn.closure.Insts.CoreOpsFunctionFnTuplePairShared7TupleU64U64U64Shared8PairU64UsizeBool.call
    refine Gives.step fun s there => ?_
    have there : sections.val[n.val]? = some s := by
      unfold Slice.index_usize at there
      split at there
      · simp at there
      · rename_i x e; have e : sections.val[n.val]? = some x := e
        rw [e,YieldLoop.same_value there]
    split
    case isFalse => exact Gives.ret (by simp)
    rename_i size_
    split
    case isFalse => exact Gives.ret (by simp)
    refine Gives.step fun _ _ => ?_
    split
    case isFalse => exact Gives.ret (by simp)
    split
    case isFalse => exact Gives.ret (by simp)
    rename_i low
    obtain ⟨z,add,sum,val⟩ := Straight.plus64 at_ size (by
      have : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,Std.U64.numBits]
      omega)
    have val : z.val = at_.val + size.val := val
    simp only [add,sum,bind_ok,lift]
    split
    case isFalse => exact Gives.ret (by simp)
    rename_i high
    have most : (core.cmp.impls.OrdU64.max s.align 1#u64).val = max s.align.val 1 := by simp
    have pos : (core.cmp.impls.OrdU64.max s.align 1#u64).val ≠ 0 := by omega
    obtain ⟨r,run,rem⟩ := Straight.result (UScalar.rem_spec at_ (y := core.cmp.impls.OrdU64.max s.align 1#u64) pos)
    simp only [run,bind_ok]
    refine Gives.ret fun zero => ⟨⟨s,there,size_,?_⟩,low,?_⟩
    · have zero : r = 0#u64 := by simpa using zero
      have : r.val = 0 := by rw [zero]; rfl
      rw [← most]; exact Nat.dvd_of_mod_eq_zero (by rw [← rem]; exact this)
    · rw [← val]; exact high) _ asked
  dsimp only at known
  cases b with
  | false => exact Gives.ret ⟨[],by simp,.inl rfl,by simp⟩
  | true =>
  refine Gives.step fun m mapped => Gives.step fun slots1 more => Gives.ret ?_
  obtain rfl := YieldLoop.same_value mapped
  have shown := both.map in_turn.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared4TupleU64U64U64Shared5PairU64UsizePairU64Usize ()
    (fun p : Was × Now => (p.1.2.1,p.2.2)) (fun _ _ => rfl)
  have more := YieldLoop.extended_by (into := core.iter.traits.collect.IntoIterator.Blanket _) shown slots rfl _ more
  exact ⟨old.val.zip own.val,more,.inr ⟨rfl,same⟩,known rfl⟩

/-- What is known of the places given: `pairs` has each with its section. -/
structure Known (replaced : Slice (Std.U64 × Std.U64 × Bool)) (sections : Slice Sec) (kind : Std.U32) (pairs : List (Was × Now)) : Prop where
  /-- Each place is one that the object had, and it goes to one section only. -/
  had : (pairs.map fun p => (p.1.2.1,p.1.2.2)).Subperm (replaced.val.map fun r => (r.1,r.2.1))
  once : (pairs.map fun p => p.2.2.val).Nodup
  /-- The section is of this kind, and has the size of the place, which is aligned. -/
  suits : ∀ p ∈ pairs, ∃ s, sections.val[p.2.2.val]? = some s ∧ s.kind = kind ∧ s.size = p.1.2.2 ∧ s.size.val ≠ 0 ∧ max s.align.val 1 ∣ p.1.2.1.val

private theorem split_exact {α : Type} (s : Slice α) (n : Std.Usize) : Gives (core.slice.Slice.split_at s n) fun r => s.val = r.1.val ++ r.2.val := by
  unfold core.slice.Slice.split_at
  split
  · exact Gives.ret (by simp)
  · intro r ran; simp at ran

private theorem cut_exact {α : Type} (s : Slice α) (n : Std.Usize) {a b : Slice α}
    (h : core.slice.Slice.split_at (alloc.vec.Vec.deref ⟨s⟩) n = ok (a,b)) : s.val = a.val ++ b.val := by
  have := split_exact _ _ _ h
  rw [alloc.vec.Vec.deref,Slice.from_val] at this; exact this

/-- What the two passes give, together. -/
private theorem both {object : bald_elf_replace_object.Object} {replaced : Slice (Std.U64 × Std.U64 × Bool)} {kind : Std.U32} {start stop : Std.U64}
    {old own : alloc.vec.Vec _} {s2 : Slice Was} {s5 : Slice Now}
    (was : (old.val.map fun o : Was => (o.2.1,o.2.2)).Sublist (replaced.val.map fun r => (r.1,r.2.1)))
    (once : (own.val.map fun w : Now => w.2.val).Nodup)
    (mine : ∀ w ∈ own.val, ∃ s, (alloc.vec.Vec.deref object.elf.sections).val[w.2.val]? = some s ∧ s.kind = kind ∧ s.size.val ≠ 0)
    (perm : s2.val.Perm old.val) (perm1 : s5.val.Perm own.val) (fine : ∀ o ∈ s2.val, o.2.1.val + o.2.2.val < 2^64)
    {old2 oldN : Slice Was} {own2 ownN : Slice Now} {b b1 : Bool} {slots slots1 : alloc.vec.Vec Now} (cut : s2.val = old2.val ++ oldN.val)
    (cut1 : s5.val = own2.val ++ ownN.val)
    (one : in_turn old2 own2 (alloc.vec.Vec.deref object.elf.sections) (start,stop) (alloc.vec.Vec.new _) = ok (b,slots))
    (two : in_turn oldN ownN (alloc.vec.Vec.deref object.elf.sections) (start,stop) slots = ok (b1,slots1)) : ∃ pairs : List (Was × Now),
      slots1.val = pairs.map (fun p => (p.1.2.1,p.2.2)) ∧ Known replaced (alloc.vec.Vec.deref object.elf.sections) kind pairs := by
  obtain ⟨p,is,from_,fit⟩ := turn_exact _ _ _ _ _ _ (fun o m => fine o (by rw [cut]; simp [m])) _ one
  obtain ⟨q,is1,from1,fit1⟩ := turn_exact _ _ _ _ _ _ (fun o m => fine o (by rw [cut]; simp [m])) _ two
  dsimp only at is is1
  have firsts {p : List (Was × Now)} {o : Slice Was} {w : Slice Now} (h : p = [] ∨ p = o.val.zip w.val ∧ o.val.length = w.val.length) :
      (p.map (·.1)).Sublist o.val ∧ (p.map (·.2)).Sublist w.val := by
    rcases h with rfl | ⟨rfl,e⟩
    · exact ⟨by simp,by simp⟩
    · exact ⟨by rw [List.map_fst_zip (Nat.le_of_eq e)],by rw [List.map_snd_zip (Nat.le_of_eq e.symm)]⟩
  have olds : ((p ++ q).map (·.1)).Sublist s2.val := by rw [cut,List.map_append]; exact (firsts from_).1.append (firsts from1).1
  have owns : ((p ++ q).map (·.2)).Sublist s5.val := by rw [cut1,List.map_append]; exact (firsts from_).2.append (firsts from1).2
  refine ⟨p ++ q,by rw [is1,is,List.map_append]; simp,⟨?_,?_,?_⟩⟩
  · have a := (olds.map fun o : Was => (o.2.1,o.2.2)).subperm
    rw [List.map_map] at a
    exact a.trans ((perm.map _).subperm.trans was.subperm)
  · have a := owns.map fun w : Now => w.2.val
    rw [List.map_map] at a
    exact ((perm1.map fun w : Now => w.2.val).nodup_iff.mpr once).sublist a
  · intro x m
    obtain ⟨s,there,is_,some_⟩ := mine x.2 (perm1.mem_iff.mp (owns.subset (List.mem_map_of_mem m)))
    obtain ⟨⟨s',there',size,dvd⟩,_⟩ : Fit _ x.1 x.2 ∧ _ := by
      rcases List.mem_append.mp m with m | m
      · exact fit x m
      · exact fit1 x m
    obtain rfl := Option.some.inj (there.symm.trans there')
    exact ⟨s,there,is_,size,some_,dvd⟩

/-- **Initializer sections.** Those of one kind go to old places of the object in the array of that kind, no two to one, or stay without. -/
theorem slots_exact (image : bald_elf_replace_elf.Elf) (object : bald_elf_replace_object.Object) (replaced : Slice (Std.U64 × Std.U64 × Bool)) (priorities)
    (kind : Std.U32) (kept) (several : Bool) (short : ∀ r ∈ replaced.val, r.1.val + r.2.1.val < 2^64) :
    Gives (array_slots image object (replaced,priorities) kind (kept,several)) fun slots => ∃ pairs : List (Was × Now),
      slots.val = pairs.map (fun p => (p.1.2.1,p.2.2)) ∧ Known replaced (alloc.vec.Vec.deref object.elf.sections) kind pairs := by
  have nothing {vs : alloc.vec.Vec Now} (e : vs = alloc.vec.Vec.new _) : ∃ pairs : List (Was × Now),
      vs.val = pairs.map (fun p => (p.1.2.1,p.2.2)) ∧ Known replaced (alloc.vec.Vec.deref object.elf.sections) kind pairs :=
    ⟨[],by simp [e],⟨by simp,by simp,by simp⟩⟩
  unfold array_slots
  dsimp only
  refine Gives.step fun o _ => ?_
  cases o with
  | none => exact Gives.ret (nothing rfl)
  | some plain =>
  refine Gives.step fun i _ => Gives.step fun arrays _ => Gives.step fun ⟨o1,arrays1⟩ _ => Gives.step fun ⟨o2,_⟩ _ => ?_
  cases o1 with
  | none => exact Gives.ret (nothing rfl)
  | some array =>
  cases o2 with
  | some _ => exact Gives.ret (nothing rfl)
  | none =>
  refine Gives.step fun stop _ => ?_
  cases priorities with
  | none => exact Gives.ret (nothing rfl)
  | some priorities =>
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨replaced,0⟩ : core.slice.iter.Iter (Std.U64 × Std.U64 × Bool)) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  refine Gives.step fun old was => Gives.step fun ⟨s1,back⟩ view => Gives.step fun s2 sort => Gives.step fun it1 h1 => Gives.step fun it2 h2 =>
    Gives.step fun own now => Gives.step fun ⟨s4,back1⟩ view1 => Gives.step fun s5 sort1 => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value view)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value view1)
  obtain rfl := YieldLoop.same_value h1
  obtain rfl := YieldLoop.same_value h2
  have was := old_exact _ _ _ _ _ was
  obtain ⟨once,mine⟩ := own_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ now
  have perm : s2.val.Perm old.val := by
    obtain ⟨out,run,p,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ old.slice before3 order3)
    rw [← YieldLoop.same_value (run.symm.trans sort)]; exact p
  have perm1 : s5.val.Perm own.val := by
    obtain ⟨out,run,p,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ own.slice before2 order2)
    rw [← YieldLoop.same_value (run.symm.trans sort1)]; exact p
  have fine : ∀ o ∈ s2.val, o.2.1.val + o.2.2.val < 2^64 := by
    intro o m
    have m := was.subset (List.mem_map_of_mem (f := fun o : Was => (o.2.1,o.2.2)) (perm.mem_iff.mp m))
    obtain ⟨r,m,e⟩ := List.mem_map.mp m
    have := short r m
    rw [← (Prod.mk.inj e).1,← (Prod.mk.inj e).2]; exact this
  dsimp only
  split
  · split
    · refine Gives.step fun _ _ => Gives.step fun ⟨old2,oldN⟩ cut => Gives.step fun _ _ => Gives.step fun ⟨own2,ownN⟩ cut1 =>
        Gives.step fun ⟨b,slots⟩ one => Gives.step fun ⟨b1,slots1⟩ two => ?_
      have known := both was once mine perm perm1 fine (cut_exact s2 _ cut) (cut_exact s5 _ cut1) one two
      split <;> cases b <;> cases b1 <;> first | exact Gives.ret known | exact Gives.ret (nothing rfl)
    · exact Gives.ret (nothing rfl)
  · refine Gives.step fun _ _ => Gives.step fun ⟨old2,oldN⟩ cut => Gives.step fun _ _ => Gives.step fun ⟨own2,ownN⟩ cut1 =>
      Gives.step fun ⟨b,slots⟩ one => Gives.step fun ⟨b1,slots1⟩ two => ?_
    have known := both was once mine perm perm1 fine (cut_exact s2 _ cut) (cut_exact s5 _ cut1) one two
    split <;> cases b <;> cases b1 <;> first | exact Gives.ret known | exact Gives.ret (nothing rfl)

#print axioms slots_exact
#print axioms own_exact
#print axioms old_exact
end InitializerPlaces
