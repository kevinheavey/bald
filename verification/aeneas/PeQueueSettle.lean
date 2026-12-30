import PeQueueRounds

/-! Bald goes on with rounds over the fallbacks until one neither sets a fallback nor leaves anything in the queue (`Drain::settle`). -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Asked)
set_option linter.unusedSectionVars false

theorem loud_ok {rounds : bald_pe_extract_fresh.rounds.Rounds} (fresh : bald_pe_extract_fresh.rounds.Rounds.Insts.CoreDefaultDefault.default = ok rounds) :
    rounds.quiet = false := by
  unfold bald_pe_extract_fresh.rounds.Rounds.Insts.CoreDefaultDefault.default at fresh
  obtain ⟨_,_,fresh⟩ := bind_ok.mp fresh
  obtain ⟨_,_,fresh⟩ := bind_ok.mp fresh
  obtain ⟨_,_,fresh⟩ := bind_ok.mp fresh
  obtain ⟨_,e,fresh⟩ := bind_ok.mp fresh
  cases same e
  cases same fresh
  rfl

/-- Nothing is kept at first. -/
theorem new_kept {rounds : bald_pe_extract_fresh.rounds.Rounds} (fresh : bald_pe_extract_fresh.rounds.Rounds.Insts.CoreDefaultDefault.default = ok rounds)
    {cond : State → Nat × Nat → Bool} {s : State} : PeRoundsRust.Kept cond rounds s := by
  have loud := loud_ok fresh
  unfold bald_pe_extract_fresh.rounds.Rounds.Insts.CoreDefaultDefault.default at fresh
  obtain ⟨_,_,fresh⟩ := bind_ok.mp fresh
  obtain ⟨_,a,fresh⟩ := bind_ok.mp fresh
  obtain ⟨_,b,fresh⟩ := bind_ok.mp fresh
  obtain ⟨_,_,fresh⟩ := bind_ok.mp fresh
  cases same a
  cases same b
  cases same fresh
  exact ⟨fun no => absurd rfl no,.nil,fun on => by rw [loud] at on; cases on⟩

/-- A run of the queue that does nothing keeps it. -/
theorem kept_run {cond : State → Nat × Nat → Bool} {rounds : bald_pe_extract_fresh.rounds.Rounds} {s t : State} (h : PeRoundsRust.Kept cond rounds s) (same_ : rounds.quiet = true → t = s) :
    PeRoundsRust.Kept cond rounds t := ⟨h.table,h.up,fun on => by rw [same_ on]; exact h.fresh on⟩

/-- The fallbacks of the files, in the order of their names' spelling. -/
def sorted (key : Nat → List Nat) (s : State) : List (Nat × Nat) := s.declared.mergeSort fun a b => !decide (key b.1 < key a.1)

theorem copied {T : Type} {inst : core.clone.Clone T} {s : Slice T} {v : alloc.vec.Vec T} (same_ : ∀ x, inst.clone x = ok x)
    (ran : alloc.slice.Slice.to_vec inst s = ok v) : v.val = s.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec inst s fun x _ => same_ x)
  rw [ran] at run; cases same run; subst is; rfl

/-- **`Selection::begin`** has the fallbacks of the files in order, if a quiet round left them so. -/
theorem order_ok {spot} {q : Queue} {s : State} {rounds rounds1 : bald_pe_extract_fresh.rounds.Rounds} {b} (shows : Shows spot q s)
    (kept : rounds.quiet = true → pairs rounds.declared.val = sorted spot.key s) (h : Selection.begin q.selection rounds = ok (b,rounds1)) :
    pairs rounds1.declared.val = sorted spot.key s := by
  unfold Selection.begin at h
  obtain ⟨b1,_,h⟩ := bind_ok.mp h
  obtain ⟨b2,_,h⟩ := bind_ok.mp h
  dsimp only at h
  unfold bald_pe_extract_fresh.rounds.Rounds.begin at h
  split at h
  · rename_i quiet
    cases same h
    simp only [Bool.and_eq_true] at quiet
    exact kept quiet.1
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨v,copy,h⟩ := bind_ok.mp h
    have copy : v.val = q.selection.declared.val := (copied (fun ⟨a,b,c⟩ => by simp [core.clone.CloneTuple3.clone,alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone]) copy).trans (deref_val _)
    obtain ⟨⟨sl,put⟩,borrow,h⟩ := bind_ok.mp h
    cases same borrow
    obtain ⟨out,sort,h⟩ := bind_ok.mp h
    cases same h
    let below : (Slice Std.U8 × (Std.Usize × Std.Usize)) → (Slice Std.U8 × (Std.Usize × Std.Usize)) → Bool :=
      fun a b => decide (spot.key a.2.1.val < spot.key b.2.1.val)
    have order_ : bald_par.sort.Order (fun a b => do
        let (o,_) ← bald_pe_extract_fresh.rounds.Rounds.begin.closure.Insts.CoreOpsFunctionFnMutPairShared2TupleArcSliceU8UsizeUsizeShared3TupleArcSliceU8UsizeUsizeOrdering.call_mut () (a,b)
        ok o) v.val below := by
      refine ⟨fun a ha b hb => ?_,fun a _ b _ h => ?_,fun a _ b _ c _ h k => ?_⟩
      · rw [copy] at ha hb
        have ka := shows.noted.spelt a ha
        have kb := shows.noted.spelt b hb
        obtain ⟨a1,a2,a3⟩ := a
        obtain ⟨b1,b2,b3⟩ := b
        obtain ⟨o,run⟩ := bytes_run a1.val b1.val
        refine ⟨o,?_,by rw [bytes_ok run,ka,kb]; simp [below]⟩
        exact bind_ok.mpr ⟨(o,()),bind_ok.mpr ⟨o,run,rfl⟩,rfl⟩
      · simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at h ⊢
        exact lt_asymm h
      · simp only [below,decide_eq_false_iff_not,not_lt] at h k ⊢
        exact le_trans h k
    obtain ⟨out',run,is⟩ := ParLaws.stable_ok (s := v.slice) order_
    unfold alloc.slice.Slice.sort_by at sort
    have same_ : out = out' := same (sort.symm.trans run)
    subst same_
    show pairs out.val = _
    have is : out.val = q.selection.declared.val.mergeSort fun a b => !below b a := by
      rw [is]; exact congrArg (List.mergeSort · fun a b => !below b a) copy
    rw [is]
    unfold sorted
    rw [shows.noted.same]
    exact List.map_mergeSort fun _ _ _ _ => rfl

/-- The rounds over the fallbacks, with the runs of the queue between them. `more` is one round, which sets fallbacks and refers to optional roots. -/
inductive Settles (w : PeQueue.World) (key : Nat → List Nat) (optional : List Nat) : State → State → Prop
  | last {s : State} (none_ : fell s (sorted key s) = false) (empty : (turn s [] (sorted key s) optional).queue = []) :
      Settles w key optional s (turn s [] (sorted key s) optional)
  | more {s t u : State} (some_ : fell s (sorted key s) = true ∨ (turn s [] (sorted key s) optional).queue ≠ [])
      (run : State.Drains w (turn s [] (sorted key s) optional) t) (rest : Settles w key optional t u) : Settles w key optional s u

/-- A round adds names and work. -/
theorem grows_wish (s : State) (id : Nat) : PeQueue.Grows s (wish s id) := by
  unfold wish; split
  · exact PeQueue.grows_refer s id
  · exact .refl s

theorem Due.wish {s : State} (h : PeQueue.Due s) (id : Nat) : PeQueue.Due (wish s id) := by
  unfold PeQueueRust.wish; split
  · exact h.refer id
  · exact h

theorem grows_turn (s : State) (l : List (Nat × Nat)) (optional : List Nat) : PeQueue.Grows s (turn s [] l optional) :=
  (PeQueue.grows_fold (fun s p => by split <;> [exact PeQueue.grows_alias s _ _; exact .refl s]) l s).trans (PeQueue.grows_fold grows_wish _ _)

theorem Due.turn {s : State} (h : PeQueue.Due s) (l : List (Nat × Nat)) (optional : List Nat) : PeQueue.Due (turn s [] l optional) :=
  PeQueue.Due.fold Due.wish _ (PeQueue.Due.fold (f := fun (s : State) (p : Nat × Nat) => if s.ready p.1 p.2 then s.alias p.1 p.2 else s)
    (fun {s} h p => show PeQueue.Due (if s.ready p.1 p.2 then s.alias p.1 p.2 else s) by split <;> [exact h.alias _ _; exact h]) l h)

theorem Meant.wish {w : PeQueue.World} {s : State} (h : PeQueue.Meant w s) (id : Nat) : PeQueue.Meant w (wish s id) := by
  unfold PeQueueRust.wish; split <;> [exact h.refer _; exact h]

theorem Meant.turn {w : PeQueue.World} {s : State} (h : PeQueue.Meant w s) (l : List (Nat × Nat)) (optional : List Nat) : PeQueue.Meant w (turn s [] l optional) :=
  PeQueue.Meant.fold Meant.wish _
    (PeQueue.Meant.fold (f := fun (s : State) (p : Nat × Nat) => if s.ready p.1 p.2 then s.alias p.1 p.2 else s)
    (fun {s} h p => show PeQueue.Meant w (if s.ready p.1 p.2 then s.alias p.1 p.2 else s) by split <;> [exact h.alias _ _; exact h]) l h)

theorem turn_declared (s : State) (l : List (Nat × Nat)) (optional : List Nat) : (turn s [] l optional).declared = s.declared := by
  unfold turn
  rw [PeQueue.fold_same State.declared (fun s a => by unfold wish; split <;> [exact PeQueue.refer_declared ..; rfl])]
  exact PeQueue.fold_same State.declared (fun s a => by split <;> [exact PeQueue.refer_declared ..; rfl]) l s

theorem drained {w : PeQueue.World} {s t : State} (h : State.Drains w s t) (empty : s.queue = []) : t = s := by
  cases h with
  | done => rfl
  | next front => rw [empty] at front; cases front

theorem step_aliased (w : PeQueue.World) (s : State) (j : PeQueue.Job) : (s.step w j).aliased = s.aliased := by
  have take : ∀ (s : State) r, (s.take r).aliased = s.aliased := fun s r => by
    unfold State.take
    rw [PeQueue.fold_same State.aliased (fun s a => by unfold State.declare; split <;> rfl),PeQueue.fold_same State.aliased (f := State.ban) (fun _ _ => rfl),
      (PeQueue.asks_same _ _).2.1,(PeQueue.refers_same _ _).2.1,PeQueue.fold_same State.aliased (f := State.define) (fun _ _ => rfl)]
  unfold State.step
  split
  · exact take ..
  · refine PeQueue.fold_same State.aliased (fun s a => ?_) _ _
    rw [PeQueue.State.offer_eq]
  · split
    · rfl
    · exact take ..

theorem drains_aliased {w : PeQueue.World} {s t : State} (h : State.Drains w s t) : t.aliased = s.aliased := by
  induction h with
  | done => rfl
  | next _ _ ih => rw [ih,step_aliased]

theorem Asked.drains {w : PeQueue.World} {W : Member → Prop} (true_ : w.True W) {s t : State} (run : State.Drains w s t) (h : Asked w W (fun _ => False) s) :
    Asked w W (fun _ => False) t := by
  induction run with
  | done => exact h
  | next front _ ih => exact ih (h.step true_ front)

section
variable {L I N C : Type} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
  {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)}

/-- **`Drain::settle`**: rounds and runs of the queue follow each other as in the model, until a round changes nothing. -/
theorem rounds_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {W : Member → Prop} (true_ : spot.w.True W)
    {d d' : Drain L I N} {q r : Queue} {hs hs' : std.collections.hash.set.HashSet Std.Usize} {optional : Slice Std.Usize}
    {stage : Std.Usize} {back u} {s : State}
    (supplied : Supplied spot key li ii ni good d)
    (h : Drain.settle li ii ni d q hs (true,optional) (stage,none) = ok (.Ok u,d',back,r,hs')) (held : Held spot good q d.load s)
    (asked : Asked spot.w W (fun _ => False) s) (aliased : ∀ id : Std.Usize, s.aliased id.val = decide (id ∈ hs.keys)) :
    Same d d' ∧ ∃ t, Settles spot.w spot.key (names optional.val) s t ∧ Held spot good r d'.load t ∧ Asked spot.w W (fun _ => False) t ∧
      ∀ id : Std.Usize, t.aliased id.val = decide (id ∈ hs'.keys) := by
  unfold Drain.settle at h
  dsimp only at h
  obtain ⟨rounds0,fresh,h⟩ := bind_ok.mp h
  have loud := loud_ok fresh
  obtain ⟨⟨r1,d1,q1,hs1,b1⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold Drain.settle_loop at ran
  let S := Settles spot.w spot.key (names optional.val)
  refine PartialLoop.returns_any
    (fun x : Option bald_pe_extract_fresh.rounds.FallbackRound × (Drain L I N → L) × Drain L I N × Queue × std.collections.hash.set.HashSet Std.Usize ×
        Bool × bald_pe_extract_fresh.rounds.Rounds =>
      x.1 = none ∧ Same d x.2.2.1 ∧ ∃ t, (∀ u, S t u → S s u) ∧ Held spot good x.2.2.2.1 x.2.2.1.load t ∧
        Asked spot.w W (fun _ => False) t ∧ (∀ id : Std.Usize, t.aliased id.val = decide (id ∈ x.2.2.2.2.1.keys)) ∧
        (x.2.2.2.2.2.2.quiet = true → pairs x.2.2.2.2.2.2.declared.val = sorted spot.key t) ∧ PeRoundsRust.Kept Ready x.2.2.2.2.2.2 t)
    (fun x : core.result.Result Unit anyhow.Error × Drain L I N × Queue × std.collections.hash.set.HashSet Std.Usize × (Drain L I N → Drain L I N) =>
      ∀ u, x.1 = .Ok u → Same d x.2.1 ∧ ∃ t, S s t ∧ Held spot good x.2.2.1 x.2.1.load t ∧ Asked spot.w W (fun _ => False) t ∧
        ∀ id : Std.Usize, t.aliased id.val = decide (id ∈ x.2.2.2.1.keys))
    ?_ ⟨rfl,⟨rfl,rfl,rfl⟩,s,fun _ h => h,held,asked,aliased,fun q => (by rw [loud] at q; cases q),new_kept fresh⟩ ran u rfl
  rintro ⟨o,bk,d1,q1,hs1,first,rounds⟩ out ⟨none_,kept,t,on,held,asked,aliased,quiet,keep⟩ one
  dsimp only at none_ kept held aliased quiet keep one
  subst none_
  have shows := held.shows
  unfold Drain.settle_loop.body at one
  dsimp only [core.option.Option.take] at one
  obtain ⟨⟨r1,q2,hs2,rounds2⟩,round,one⟩ := bind_ok.mp one
  cases r1 with
  | Err x =>
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same one
    exact fun v is => (residual_err e is).elim
  | Ok v =>
  obtain ⟨_,e,one⟩ := bind_ok.mp one
  cases same e
  obtain ⟨b,rounds1,begin_,did⟩ := round_ok wide round shows asked aliased keep
  rw [order_ok shows quiet begin_,shows.noted.exports] at did
  obtain ⟨shows2,asked2,aliased2,found,pending,declared,silent,keep2⟩ := did
  obtain ⟨_,_,one⟩ := bind_ok.mp one
  obtain ⟨_,_,one⟩ := bind_ok.mp one
  obtain ⟨⟨r2,d2,bk2,q3⟩,run,one⟩ := bind_ok.mp one
  cases r2 with
  | Err x =>
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same one
    exact fun v is => (residual_err e is).elim
  | Ok _ =>
  obtain ⟨_,e,one⟩ := bind_ok.mp one
  cases same e
  obtain ⟨kept2,t2,drains,held3⟩ := run_ok wide (kept.supplied supplied) run (held.next supplied.loader shows2 (Due.turn held.due _ _) (Meant.turn held.meant _ _) (grows_turn t _ _))
  have kept3 : Same d d2 := kept.trans kept2
  have asked3 := Asked.drains true_ drains asked2
  have aliased3 : ∀ id : Std.Usize, t2.aliased id.val = decide (id ∈ hs2.keys) := fun id => by rw [drains_aliased drains]; exact aliased2 id
  obtain ⟨b1,is,one⟩ := bind_ok.mp one
  have is : b1 = (!v.discovered && !v.pending) := by
    unfold bald_pe_extract_fresh.rounds.FallbackRound.settled at is
    split at is <;> cases same is <;> rename_i d_ <;> simp [d_]
  rw [found,pending,Bool.not_not] at is
  split at one
  · rename_i yes
    cases same one
    intro _ _
    rw [is,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at yes
    cases drained drains yes.2
    exact ⟨kept3,_,on _ (.last yes.1 yes.2),held3,asked3,aliased3⟩
  · rename_i no
    cases same one
    refine ⟨rfl,kept3,t2,fun u rest => on u (.more ?_ drains rest),held3,asked3,aliased3,fun q => ?_,kept_run keep2 fun q => drained drains (List.isEmpty_iff.mp (silent ▸ q))⟩
    · rw [is,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff,not_and_or,Bool.not_eq_false] at no
      exact no
    · dsimp only at q ⊢
      rw [silent] at q
      cases drained drains (List.isEmpty_iff.mp q)
      rw [declared,order_ok shows quiet begin_]
      unfold sorted
      rw [show ∀ l, (turn t (names []) l (names optional.val)).declared = t.declared from fun l => turn_declared t l _]

end
#print axioms order_ok
#print axioms rounds_ok
end PeQueueRust
