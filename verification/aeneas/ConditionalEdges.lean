import ChaseSteps

/-! The shipped fixpoint over conditional edges marks exactly what the marked sections reach. What several threads do
together is assumed: `Together` says what each parallel part must give, for any order of the threads. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind bald_gc_unwind.chase bald_gc_unwind.conditional
open ScanFrames ChaseWaiting ChaseSteps
namespace ConditionalEdges
set_option linter.unusedSimpArgs false
variable {M : Type} {marks : Marks M} {held : M → Set Id} {follows : Id → Id → Prop}

/-- What a pass has done that expands each new section at once. A marked section is old, on the list, or followed. -/
structure Swept (held : M → Set Id) (E follows : Id → Id → Prop) (m m' : M) (found : List Id) (changed : Bool) : Prop where
  added : Added E (held m) (held m')
  listed : ∀ n ∈ found, n ∈ held m'
  owed : ∀ n ∈ held m', n ∈ held m ∨ n ∈ found ∨ ∀ t, follows n t → t ∈ held m'
  quiet : changed = false → held m' = held m ∧ found = []

/-- The targets of one record, whose function is live. -/
private theorem targets_exact (c : Marking marks held follows) (E : Id → Id → Prop) (sub : ∀ a b, follows a b → E a b) (m : M) (f : Id)
    (ts : Slice Id) (all : ∀ t ∈ ts.val, E f t) {m1 m' : M} {w w' : alloc.vec.Vec Id} {b b' : Bool} (alive : f ∈ held m1)
    (start : Swept held E follows m m1 w.val b)
    (run : expand_live_dependents_loop0_loop0 marks ⟨ts,0⟩ m1 w b f = ok (m',w',b')) :
    Swept held E follows m m' w'.val b' ∧ held m1 ⊆ held m' ∧ ∀ t ∈ ts.val, t ∈ held m' := by
  unfold expand_live_dependents_loop0_loop0 at run
  refine PartialLoop.returns
    (inv := fun x : core.slice.iter.Iter Id × M × alloc.vec.Vec Id × Bool => x.1.slice.val = ts.val ∧
      Swept held E follows m x.2.1 x.2.2.1.val x.2.2.2 ∧ held m1 ⊆ held x.2.1 ∧ ∀ j t, j < x.1.i → ts.val[j]? = some t → t ∈ held x.2.1)
    (post := fun y : M × alloc.vec.Vec Id × Bool => Swept held E follows m y.1 y.2.1.val y.2.2 ∧ held m1 ⊆ held y.1 ∧
      ∀ t ∈ ts.val, t ∈ held y.1) ?_ ⟨rfl,start,subset_rfl,fun j t h => by simp at h⟩ run
  clear run start
  rintro ⟨it,m2,w2,b2⟩ r ⟨records,swept,grows,done_⟩ body
  dsimp only at records swept grows done_
  simp only [expand_live_dependents_loop0_loop0.body] at body
  obtain ⟨⟨o,it1⟩,next,body⟩ := ScanFrames.split body
  obtain ⟨still,item⟩ := step_iter next
  simp only [uncurry] at body
  cases o with
  | none =>
    obtain rfl := ok_injective body
    rw [records] at item
    refine ⟨swept,grows,fun t mem => ?_⟩
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
    exact done_ j t (Nat.lt_of_lt_of_le lt item) at_
  | some t =>
    obtain ⟨here,up_⟩ := item
    rw [records] at here
    obtain ⟨⟨new,m3⟩,mark,body⟩ := ScanFrames.split body
    obtain ⟨fresh,set_⟩ := c.mark _ _ _ _ _ mark
    have edge := all t (List.mem_of_getElem? here)
    have step : ∃ m4 w4 b4, r = .cont (it1,m4,w4,b4) ∧ Swept held E follows m m4 w4.val b4 ∧ held m2 ⊆ held m4 ∧ t ∈ held m4 := by
      cases new with
      | false =>
        simp only [uncurry,Bool.false_eq_true,ite_false] at body
        have there : t ∈ held m2 := by by_contra no; simpa using fresh.mpr no
        have same : held m3 = held m2 := by rw [set_]; exact Set.insert_eq_of_mem there
        refine ⟨m3,w2,b2,(ok_injective body).symm,⟨same ▸ swept.added,?_,?_,?_⟩,same.symm.subset,same ▸ there⟩
        · rw [same]; exact swept.listed
        · rw [same]; exact swept.owed
        · rw [same]; exact swept.quiet
      | true =>
        simp only [uncurry,ite_true] at body
        obtain ⟨⟨m4,w4⟩,expand,body⟩ := ScanFrames.split body
        obtain ⟨grew,direct⟩ := c.expand _ _ _ _ _ expand
        have on : t ∈ held m4 := grew.keeps (by rw [set_]; exact .inl rfl)
        have up : held m2 ⊆ held m4 := fun n h => grew.keeps (by rw [set_]; exact .inr h)
        refine ⟨m4,w4,true,(ok_injective body).symm,⟨swept.added.trans ⟨up,fun n hn => ?_⟩,fun n hn => ?_,fun n hn => ?_,by simp⟩,up,on⟩
        · rcases grew.owed n hn with h | h
          · rw [set_] at h
            rcases h with rfl | h
            · exact ⟨f,grows alive,.single edge⟩
            · exact ⟨n,h,.refl⟩
          · exact ⟨f,grows alive,(Relation.ReflTransGen.single edge).tail (sub _ _ h.1)⟩
        · rcases grew.new n hn with h | h
          · exact up (swept.listed n h)
          · exact h.1
        · rcases grew.owed n hn with h | h
          · rw [set_] at h
            rcases h with rfl | h
            · exact .inr (.inr direct)
            · rcases swept.owed n h with h | h | h
              · exact .inl h
              · exact .inr (.inl (grew.old n h))
              · exact .inr (.inr fun u e => up (h u e))
          · exact .inr (.inl h.2)
    obtain ⟨m4,w4,b4,rfl,swept4,up,on⟩ := step
    refine ⟨by rw [still]; exact records,swept4,grows.trans up,fun j u lt at_ => ?_⟩
    dsimp only at lt
    rcases Nat.lt_or_eq_of_le (show j ≤ it.i by omega) with less | rfl
    · exact up (done_ j u less at_)
    · rw [here] at at_
      obtain rfl := Option.some.inj at_
      exact on

/-- One pass over a single group. Every section that it marks and does not follow is on the list. -/
theorem expand_group_exact (c : Marking marks held follows) (asks : Asks marks held) (G : ArmedFdeGroup) (fits : UnwindPass.Fits G)
    {m m' : M} {found : alloc.vec.Vec Id} {changed : Bool} (run : expand_live_dependents marks G m = ok ((found,changed),m')) :
    Swept held (fun a b => UnwindPass.Keeps G a b ∨ follows a b) follows m m' found.val changed ∧
      ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  simp only [expand_live_dependents,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨⟨m2,w2,b2⟩,walk,run⟩ := ScanFrames.split run
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at run
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
  unfold expand_live_dependents_loop0 at walk
  refine PartialLoop.returns
    (inv := fun x : core.slice.iter.Iter Fde × M × alloc.vec.Vec Id × Bool => x.1.slice.val = G.fdes.val ∧
      Swept held (fun a b => UnwindPass.Keeps G a b ∨ follows a b) follows m x.2.1 x.2.2.1.val x.2.2.2 ∧
      ∀ j f, j < x.1.i → G.fdes.val[j]? = some f → f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held x.2.1)
    (post := fun y : M × alloc.vec.Vec Id × Bool =>
      Swept held (fun a b => UnwindPass.Keeps G a b ∨ follows a b) follows m y.1 y.2.1.val y.2.2 ∧
      ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held y.1) ?_
    ⟨by simp [alloc.vec.Vec.deref],⟨.refl _ _,by simp,fun n h => .inl h,fun _ => ⟨rfl,by simp⟩⟩,fun j f h => by simp at h⟩ walk
  clear walk
  rintro ⟨it,m1,w1,b1⟩ r ⟨records,swept,done_⟩ body
  dsimp only at records swept done_
  simp only [expand_live_dependents_loop0.body] at body
  obtain ⟨⟨o,it1⟩,next,body⟩ := ScanFrames.split body
  obtain ⟨still,item⟩ := step_iter next
  simp only [uncurry] at body
  cases o with
  | none =>
    obtain rfl := ok_injective body
    rw [records] at item
    refine ⟨swept,fun f mem => ?_⟩
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
    exact done_ j f (Nat.lt_of_lt_of_le lt item) at_
  | some f =>
    obtain ⟨here,up_⟩ := item
    rw [records] at here
    have mem := List.mem_of_getElem? here
    obtain ⟨b,ask,body⟩ := ScanFrames.split body
    have is := asks _ _ _ ask
    have step : ∃ m2 w2 b2, r = .cont (it1,m2,w2,b2) ∧
        Swept held (fun a b => UnwindPass.Keeps G a b ∨ follows a b) follows m m2 w2.val b2 ∧ held m1 ⊆ held m2 ∧
        (f.func ∈ held m1 → ∀ t ∈ UnwindPass.of G f, t ∈ held m2) := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at body
        exact ⟨m1,w1,b1,(ok_injective body).symm,swept,subset_rfl,fun h => by simpa using is.mpr h⟩
      | true =>
        simp only [ite_true] at body
        obtain ⟨s,list,body⟩ := ScanFrames.split body
        obtain ⟨ts,list',are⟩ := UnwindPass.dependents_exact G f (fits f mem)
        obtain rfl := ok_injective (list.symm.trans list')
        simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at body
        obtain ⟨⟨m2,w2,b2⟩,go,body⟩ := ScanFrames.split body
        obtain ⟨swept2,up,all⟩ := targets_exact c (fun a b => UnwindPass.Keeps G a b ∨ follows a b) (fun _ _ => .inr) m f.func s
          (fun t h => .inl ⟨f,mem,rfl,are ▸ h⟩) (is.mp rfl) swept go
        exact ⟨m2,w2,b2,(ok_injective body).symm,swept2,up,fun _ t h => all t (are ▸ h)⟩
    obtain ⟨m2,w2,b2,rfl,swept2,up,all⟩ := step
    refine ⟨by rw [still]; exact records,swept2,fun j g lt at_ alive t h => ?_⟩
    dsimp only at lt
    rcases Nat.lt_or_eq_of_le (show j ≤ it.i by omega) with less | rfl
    · exact up (done_ j g less at_ alive t h)
    · rw [here] at at_
      obtain rfl := Option.some.inj at_
      exact all (swept.added.1 alive) t h

/-- What the parallel parts must give together, for any order of the threads. The rows of the waiting records have 32 bits for each number. -/
structure Together (P : Passes M) (held : M → Set Id) (follows : Id → Id → Prop) : Prop where
  follow_groups : ∀ m (gs : Slice ArmedFdeGroup) w m', P.follow_groups m gs = ok (w,m') → (∀ G ∈ gs.val, UnwindPass.Fits G) →
    Went held (Kept gs.val) m m' [] w.val ∧ ∀ G ∈ gs.val, ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m'
  drain : ∀ m (w : alloc.vec.Vec Id) m', P.drain m w = ok m' → (∀ a ∈ w.val, a ∈ held m) →
    (∀ a ∈ held m, a ∈ w.val ∨ ∀ n, follows a n → n ∈ held m) → Added follows (held m) (held m') ∧ Closed follows (held m')
  waiting : ∀ m (gs : Slice ArmedFdeGroup) rows, P.waiting m gs = ok rows → gs.val.length < 2^32 ∧ (∀ G ∈ gs.val, G.fdes.val.length < 2^32) → (rows.val.map (key ·.1)).Pairwise (· ≤ ·) ∧
    ∀ r, r ∈ rows.val ↔ ∃ G f, Record gs.val r G f ∧ f.func ∉ held m

/-- What arming makes of the groups. At most one is shared, and it is the last. -/
structure Armed (gs : List ArmedFdeGroup) (shared : Nat) : Prop where
  fits : ∀ G ∈ gs, UnwindPass.Fits G
  same : Shared gs shared
  last : shared ≤ gs.length ∧ gs.length ≤ shared + 1
  few : gs.length < 2^32 ∧ ∀ G ∈ gs, G.fdes.val.length < 2^32

/-- The step over the shared group, if there is one. -/
private theorem shared_exact (c : Marking marks held follows) (asks : Asks marks held) (gs : Slice ArmedFdeGroup) (shared : Std.Usize)
    (armed : Armed gs.val shared.val) {done_ v : alloc.vec.Vec Bool} {m m' : M} {w w' : alloc.vec.Vec Id}
    (claims : Claimed gs.val shared.val done_.val (held m))
    (run : (if shared < Slice.len gs then (do
        let G ← Slice.index_usize gs shared
        let (s,back) ← lift (alloc.vec.Vec.deref_mut done_)
        let (s1,w1,m1) ← follow_shared marks G s w m
        let v1 := back s1
        ok (m1,v1,w1))
      else ok (m,done_,w)) = ok (m',v,w')) :
    Claimed gs.val shared.val v.val (held m') ∧ Went held (Kept gs.val) m m' w.val w'.val ∧
      ∀ g G, shared.val ≤ g → gs.val[g]? = some G → ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  have size : (Slice.len gs).val = gs.val.length := by simp
  simp only [UScalar.lt_equiv,size] at run
  by_cases more : shared.val < gs.val.length
  · rw [ite_eq_left more] at run
    obtain ⟨G,here,run⟩ := ScanFrames.split run
    have here := ScanFrames.indexed here
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry] at run
    obtain ⟨⟨s1,w1,m1⟩,step,run⟩ := ScanFrames.split run
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    have mem := List.mem_of_getElem? here
    obtain ⟨went,claims1,once⟩ := follow_shared_exact c asks gs.val shared.val armed.same shared.val (le_refl _) G here (armed.fits G mem)
      claims step
    refine ⟨claims1,⟨went.grew,went.added.1,fun n hn => ?_⟩,fun g G' late at_ => ?_⟩
    · obtain ⟨a,ha,path⟩ := went.added.2 n hn
      exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ h => ⟨G,mem,h⟩) _ _ path⟩
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
      obtain rfl : g = shared.val := by have := armed.last; omega
      rw [here] at at_
      obtain rfl := Option.some.inj at_
      exact once
  · rw [ite_eq_right more] at run
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    refine ⟨claims,.refl _ _ _,fun g G late at_ => ?_⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
    omega

private theorem front (gs : Slice ArmedFdeGroup) (shared : Std.Usize) {s : Slice ArmedFdeGroup}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice ArmedFdeGroup) gs ⟨shared⟩ = ok s) :
    s.val = gs.val.take shared.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at run
  split at run
  · rw [← ok_injective run]; simp [List.slice]
  · simp at run

/-- The state of the fixpoint fits its groups. -/
def Fine (held : M → Set Id) (gs : Slice ArmedFdeGroup) (shared : Std.Usize) (x : Conditional M) : Prop :=
  x.groups = gs ∧ x.shared = shared ∧ Claimed gs.val shared.val x.done.val (held x.marks)

/-- The worklist has every marked section whose ordinary edges are not followed. -/
def Owed (held : M → Set Id) (follows : Id → Id → Prop) (x : Conditional M) : Prop :=
  (∀ a ∈ x.worklist.val, a ∈ held x.marks) ∧ ∀ a ∈ held x.marks, a ∈ x.worklist.val ∨ ∀ n, follows a n → n ∈ held x.marks

theorem steps_exact (P : Passes M) (c : Marking P.MarksInst held follows) (asks : Asks P.MarksInst held) (together : Together P held follows)
    (gs : Slice ArmedFdeGroup) (shared : Std.Usize) (armed : Armed gs.val shared.val) :
    Steps (Conditional.Insts.Bald_gc_unwindChaseRounds P) (fun x => held x.marks) (Fine held gs shared) (Owed held follows)
      (Kept gs.val) follows := by
  constructor
  · rintro ⟨m,gs',shared',done_,wl⟩ b r' run ⟨rfl,rfl,claims⟩ drained
    dsimp only at claims drained ⊢
    simp only [Conditional.Insts.Bald_gc_unwindChaseRounds,Conditional.Insts.Bald_gc_unwindChaseRounds.pass] at run
    obtain ⟨⟨m1,found,flag⟩,first,run⟩ := ScanFrames.split run
    simp only [uncurry] at run
    obtain ⟨⟨m2,v,found2⟩,second,run⟩ := ScanFrames.split run
    simp only [uncurry] at run
    -- The groups before the shared one.
    have one : Added (fun a b => Kept gs'.val a b ∨ follows a b) (held m) (held m1) ∧ (∀ n ∈ found.val, n ∈ held m1) ∧
        (∀ n ∈ held m1, n ∈ held m ∨ n ∈ found.val ∨ ∀ t, follows n t → t ∈ held m1) ∧
        (flag = false → found.val = [] → held m1 = held m) ∧
        ∀ g G, g < shared'.val → gs'.val[g]? = some G → ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m1 := by
      by_cases single : shared' = 1#usize
      · rw [ite_eq_left single] at first
        obtain ⟨G,here,first⟩ := ScanFrames.split first
        obtain ⟨⟨⟨w1,b1⟩,t1⟩,go,first⟩ := ScanFrames.split first
        simp only [uncurry,ok.injEq,Prod.mk.injEq] at first
        obtain ⟨rfl,rfl,rfl⟩ := first
        have here := ScanFrames.indexed here
        have mem := List.mem_of_getElem? here
        obtain ⟨swept,once⟩ := expand_group_exact c asks G (armed.fits G mem) go
        refine ⟨⟨swept.added.1,fun n hn => ?_⟩,swept.listed,swept.owed,fun a _ => (swept.quiet a).1,fun g G' lt at_ => ?_⟩
        · obtain ⟨a,ha,path⟩ := swept.added.2 n hn
          exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ h => h.imp_left fun h => ⟨G,mem,h⟩) _ _ path⟩
        · obtain rfl : g = 0 := by rw [single] at lt; simp at lt; exact lt
          simp only [UScalar.ofNatCore_val_eq] at here
          have : G = G' := Option.some.inj (here.symm.trans at_)
          subst this
          exact once
      · rw [ite_eq_right single] at first
        obtain ⟨s,cut,first⟩ := ScanFrames.split first
        obtain ⟨⟨w1,t1⟩,go,first⟩ := ScanFrames.split first
        simp only [uncurry,ok.injEq,Prod.mk.injEq] at first
        obtain ⟨rfl,rfl,rfl⟩ := first
        have is := front _ _ cut
        obtain ⟨went,once⟩ := together.follow_groups _ _ _ _ go (fun G h => armed.fits G (List.mem_of_mem_take (is ▸ h)))
        refine ⟨⟨went.added.1,fun n hn => ?_⟩,fun n h => ?_,fun n h => ?_,fun _ empty => ?_,fun g G lt at_ => ?_⟩
        · obtain ⟨a,ha,path⟩ := went.added.2 n hn
          exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ ⟨G,h,k⟩ => .inl ⟨G,List.mem_of_mem_take (is ▸ h),k⟩) _ _ path⟩
        · exact (went.grew.new n h).elim (fun h => absurd h List.not_mem_nil) (·.1)
        · exact (went.grew.owed n h).imp_right fun h => .inl h.2
        · refine Set.Subset.antisymm (fun n h => ?_) went.added.1
          rcases went.grew.owed n h with h | h
          · exact h
          · rw [empty] at h; exact absurd h.2 List.not_mem_nil
        · refine once G ?_
          rw [is]
          exact List.mem_of_getElem? (i := g) (by rw [List.getElem?_take_of_lt lt]; exact at_)
    obtain ⟨added,listed,owed,quiet,once⟩ := one
    obtain ⟨claims2,went,once2⟩ := shared_exact c asks gs' shared' armed
      (fun g G f h1 h2 h3 h4 t h5 => added.1 (claims g G f h1 h2 h3 h4 t h5)) second
    have all : Added (fun a b => Kept gs'.val a b ∨ follows a b) (held m) (held m2) := added.trans ⟨went.added.1,fun n hn => by
      obtain ⟨a,ha,path⟩ := went.added.2 n hn
      exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ path⟩⟩
    have listed2 : ∀ n ∈ found2.val, n ∈ held m2 := fun n h => (went.grew.new n h).elim (fun h => went.added.1 (listed n h)) (·.1)
    have owed2 : ∀ n ∈ held m2, n ∈ found2.val ∨ ∀ t, follows n t → t ∈ held m2 := fun n h => by
      rcases went.grew.owed n h with h | h
      · rcases owed n h with h | h | h
        · exact .inr fun t e => all.1 (drained n t e h)
        · exact .inl (went.grew.old n h)
        · exact .inr fun t e => went.added.1 (h t e)
      · exact .inl h.2
    have every : ∀ a b, Kept gs'.val a b → a ∈ held m → b ∈ held m2 := by
      rintro a b ⟨G,mem,f,hf,rfl,target⟩ ha
      obtain ⟨g,at_⟩ := List.getElem?_of_mem mem
      rcases Nat.lt_or_ge g shared'.val with lt | ge
      · exact went.added.1 (once g G lt at_ f hf ha b target)
      · exact once2 g G ge at_ f hf (added.1 ha) b target
    have result : ∃ b', ok (b',(⟨m2,gs',shared',v,found2⟩ : Conditional M)) = ok (b,r') ∧ (b' = false → flag = false ∧ found2.val = []) := by
      cases flag with
      | true => exact ⟨true,by simpa using run,by simp⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        obtain ⟨e,empty,run⟩ := ScanFrames.split run
        refine ⟨!e,by simpa using run,fun h => ⟨rfl,?_⟩⟩
        have yes : e = true := by simpa using h
        rw [yes] at empty
        simpa [alloc.vec.Vec.is_empty] using empty
    obtain ⟨b',eq,quiet2⟩ := result
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective eq)
    refine ⟨⟨rfl,rfl,claims2⟩,all,⟨listed2,owed2⟩,fun no => ?_⟩
    obtain ⟨no1,no2⟩ := quiet2 no
    have none_ : found.val = [] := List.eq_nil_iff_forall_not_mem.mpr fun n h => by
      have := went.grew.old n h
      rw [no2] at this
      exact absurd this List.not_mem_nil
    have same : held m2 = held m := by
      refine Set.Subset.antisymm (fun n h => ?_) all.1
      rcases went.grew.owed n h with h | h
      · rwa [quiet no1 none_] at h
      · rw [no2] at h; exact absurd h.2 List.not_mem_nil
    exact ⟨same,fun a b e ha => same ▸ every a b e ha⟩
  · rintro ⟨m,gs',shared',done_,wl⟩ r' run ⟨rfl,rfl,claims⟩ ⟨listed,owed⟩
    dsimp only at claims listed owed ⊢
    simp only [Conditional.Insts.Bald_gc_unwindChaseRounds,Conditional.Insts.Bald_gc_unwindChaseRounds.drain] at run
    obtain ⟨⟨w,w'⟩,taken,run⟩ := ScanFrames.split run
    simp only [uncurry] at run
    obtain ⟨m1,go,run⟩ := ScanFrames.split run
    obtain rfl := ok_injective run
    have is : w = wl := by
      simp only [core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq,Prod.mk.injEq] at taken
      exact taken.1.symm
    subst is
    obtain ⟨added,closed⟩ := together.drain _ _ _ go listed owed
    refine ⟨⟨rfl,rfl,fun g G f h1 h2 h3 h4 t h5 => added.1 (claims g G f h1 h2 h3 h4 t h5)⟩,⟨added.1,fun n hn => ?_⟩,closed⟩
    obtain ⟨a,ha,path⟩ := added.2 n hn
    exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ => .inr) _ _ path⟩
  · rintro ⟨m,gs',shared',done_,wl⟩ r' run ⟨rfl,rfl,claims⟩ drained
    dsimp only at claims drained ⊢
    simp only [Conditional.Insts.Bald_gc_unwindChaseRounds,Conditional.Insts.Bald_gc_unwindChaseRounds.finish] at run
    obtain ⟨rows,wait,run⟩ := ScanFrames.split run
    obtain ⟨s,cut,run⟩ := ScanFrames.split run
    obtain ⟨⟨w1,m1⟩,go,run⟩ := ScanFrames.split run
    simp only [uncurry] at run
    obtain ⟨⟨m2,v,w2⟩,second,run⟩ := ScanFrames.split run
    simp only [uncurry,lift,alloc.vec.Vec.deref_mut,bind_ok] at run
    obtain ⟨⟨d3,w3,m3⟩,chase,run⟩ := ScanFrames.split run
    simp only [uncurry] at run
    obtain rfl := ok_injective run
    have is := front _ _ cut
    obtain ⟨went1,once1⟩ := together.follow_groups _ _ _ _ go (fun G h => armed.fits G (List.mem_of_mem_take (is ▸ h)))
    obtain ⟨claims2,went2,once2⟩ := shared_exact c asks gs' shared' armed
      (fun g G f h1 h2 h3 h4 t h5 => went1.added.1 (claims g G f h1 h2 h3 h4 t h5)) second
    obtain ⟨sorted,table⟩ := together.waiting _ _ _ wait armed.few
    have went : Went held (Kept gs'.val) m m2 [] w2.val := Went.trans ⟨went1.grew,went1.added.1,fun n hn => by
      obtain ⟨a,ha,path⟩ := went1.added.2 n hn
      exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ ⟨G,h,k⟩ => ⟨G,List.mem_of_mem_take (is ▸ h),k⟩) _ _ path⟩⟩ went2
    refine finish_exact c gs' shared' (alloc.vec.Vec.deref rows) armed.fits armed.same (by simpa [alloc.vec.Vec.deref] using sorted)
      (fun r => by simpa [alloc.vec.Vec.deref] using table r) armed.few drained went claims2 ?_ chase
    intro G mem f hf alive t target
    obtain ⟨g,at_⟩ := List.getElem?_of_mem mem
    rcases Nat.lt_or_ge g shared'.val with lt | ge
    · refine went2.added.1 (once1 G ?_ f hf alive t target)
      rw [is]
      exact List.mem_of_getElem? (i := g) (by rw [List.getElem?_take_of_lt lt]; exact at_)
    · exact once2 g G ge at_ f hf (went1.added.1 alive) t target

/-- The shipped fixpoint, from marks whose ordinary edges are all followed. -/
theorem fixpoint_exact (P : Passes M) (c : Marking P.MarksInst held follows) (asks : Asks P.MarksInst held) (together : Together P held follows)
    (gs : Slice ArmedFdeGroup) (shared : Std.Usize) (armed : Armed gs.val shared.val) {m m' : M} (drained : Closed follows (held m))
    (run : fixpoint P m gs shared = ok m') :
    held m' = {n | ∃ a ∈ held m, Relation.ReflTransGen (fun a b => Kept gs.val a b ∨ follows a b) a n} := by
  unfold fixpoint at run
  obtain ⟨done_,made,run⟩ := ScanFrames.split run
  obtain ⟨x,settled,run⟩ := ScanFrames.split run
  obtain rfl := ok_injective run
  refine settle_exact (steps_exact P c asks together gs shared armed) ⟨rfl,rfl,?_⟩ drained settled
  intro g G f _ _ _ claimed_
  exfalso
  have no : ∀ b ∈ done_.val, b = false := by
    split at made
    · obtain ⟨G',_,made⟩ := ScanFrames.split made
      obtain ⟨v,run_,is⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len G'.lsdas) (by simp))
      obtain rfl := ok_injective (made.symm.trans run_)
      intro b mem
      rw [is.1] at mem
      exact List.eq_of_mem_replicate mem
    · rw [← ok_injective made]; simp
  exact absurd (no _ (List.mem_of_getElem? claimed_)) (by simp)

#print axioms steps_exact
#print axioms fixpoint_exact
#print axioms expand_group_exact
end ConditionalEdges
