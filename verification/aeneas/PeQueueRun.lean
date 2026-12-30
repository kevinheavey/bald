import PeQueueLibraries

/-! Bald's queue for `lld-link` runs until it is empty (`Drain::run`) and does what the model says. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Steps)
variable {L I N C : Type} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
  {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)}

theorem residual_err {α : Type} {e : core.result.Result Never anyhow.Error} {r : core.result.Result α anyhow.Error} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) e = ok r) (is : r = .Ok u) :
    False := by
  subst is
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  cases e with
  | Ok x => exact nomatch x
  | Err e => obtain ⟨_,_,h⟩ := bind_ok.mp h; cases same h

omit [Calls σ] in
theorem note_exports_ok {d : Drain L I N} {q r : Queue} {m} (late : d.late_exports.entries = []) (h : Drain.note_exports li ii ni d q m = ok r) : r = q := by
  unfold Drain.note_exports at h
  obtain ⟨o,get,h⟩ := bind_ok.mp h
  have : o = none := by
    unfold std.collections.hash.map.HashMap.get at get
    rw [late] at get
    exact (same get).symm
  subst this
  exact (same h).symm

/-- **`Drain::load`** asks the loader, and may keep where the walk is. -/
theorem load_ok {spot : Place} {good : State → L → Prop} (loader : Loads spot li good) {d d' : Drain L I N} {q : Queue} {m : Std.Usize × Std.U64} {reason : Std.Usize} {point back}
    {x : Loaded} (h : Drain.impl.load li ii ni d q m reason point = ok (.Ok x,d',back)) {s : State} (g : good s d.load) (new : s.pulled (plainly m) = false) (mine : reason.val ∈ (spot.w.member (plainly m)).defines)
    (shows : Shows spot q {s with pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]}) :
    Same d d' ∧ good {s with pulled := PeQueue.mark s.pulled (plainly m)} d'.load ∧ Right spot s (plainly m) x := by
  unfold Drain.impl.load at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨frontier,at_,h⟩ := bind_ok.mp h
  obtain ⟨⟨r,l⟩,load,h⟩ := bind_ok.mp h
  cases r with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok y =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  obtain ⟨x1,into,h⟩ := bind_ok.mp h
  obtain ⟨g1,right⟩ := loader.one g new mine shows at_ load
  have right := right x1 into
  obtain ⟨p,_,h⟩ := bind_ok.mp h
  split at h
  · generalize core.mem.replace d.tried true = pair at h
    obtain ⟨b1,b2⟩ := pair
    cases b1 with
    | true => cases same h; exact ⟨⟨rfl,rfl,rfl⟩,g1,right⟩
    | false =>
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases same h; exact ⟨⟨rfl,rfl,rfl⟩,g1,right⟩
  · cases same h; exact ⟨⟨rfl,rfl,rfl⟩,g1,right⟩

/-- **`Drain::run`: Bald's queue runs until it is empty, and what it did is what the model's queue does.** -/
theorem run_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {d d' : Drain L I N} {q r : Queue} {s0 : State} {point back u}
    (supplied : Supplied spot key li ii ni good d) (h : Drain.run li ii ni d q point = ok (.Ok u,d',back,r)) (held : Held spot good q d.load s0) :
    Same d d' ∧ ∃ t, State.Drains spot.w s0 t ∧ Held spot good r d'.load t := by
  unfold Drain.run at h
  obtain ⟨⟨r1,d1,q1,b1⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold Drain.run_loop at ran
  refine PartialLoop.returns_any
    (fun x : (Drain L I N → L) × Drain L I N × Queue × Std.Usize => Same d x.2.1 ∧ ∃ s, Steps spot.w s0 s ∧ Held spot good x.2.2.1 x.2.1.load s)
    (fun x : core.result.Result Unit anyhow.Error × Drain L I N × Queue × (Drain L I N → Drain L I N) =>
      ∀ u, x.1 = .Ok u → Same d x.2.1 ∧ ∃ t, State.Drains spot.w s0 t ∧ Held spot good x.2.2.1 x.2.1.load t)
    ?_ ⟨.refl d,s0,.refl _,held⟩ ran u rfl
  rintro ⟨bk,d1,q1,n⟩ out ⟨kept,s,sofar,held⟩ one
  dsimp only at kept held one
  unfold Drain.run_loop.body at one
  obtain ⟨⟨b,d2,bk2,q2,n2⟩,many,one⟩ := bind_ok.mp one
  obtain ⟨kept2,s2,steps,held⟩ := take_many_ok wide (kept.supplied supplied) many held
  have kept : Same d d2 := kept.trans kept2
  have shows := held.shows
  have sofar := sofar.trans steps
  cases b with
  | true => cases same one; exact ⟨kept,s2,sofar,held⟩
  | false =>
  obtain ⟨⟨o,vd⟩,pop,one⟩ := bind_ok.mp one
  cases same pop
  have queue := shows.queue
  cases tasks : q2.tasks with
  | nil =>
    rw [tasks] at one queue
    cases same one
    intro u _
    refine ⟨kept,s2,sofar.drains (List.forall₂_nil_right_iff.mp queue),?_⟩
    have e : (⟨[],q2.selection,q2.single,q2.patience⟩ : Queue) = q2 := by rw [← tasks]
    show Held spot good ⟨[],q2.selection,q2.single,q2.patience⟩ d2.load s2
    rw [e]; exact held
  | cons task ts =>
    rw [tasks] at one queue
    obtain ⟨j,js,stands,rest,front⟩ := List.forall₂_cons_right_iff.mp queue
    dsimp only [List.head?_cons,List.tail_cons] at one
    -- One step of the model.
    have on : ∀ {t}, t = ({s2 with queue := js}).step spot.w j → Steps spot.w s0 t := fun e => sofar.trans (.step front (e ▸ .refl _))
    -- What holds after it.
    have holds : ∀ {t q3 l}, t = ({s2 with queue := js}).step spot.w j → Shows spot q3 t → good t l → Held spot good q3 l t := fun e sh g => by
      have one : Steps spot.w s2 (({s2 with queue := js}).step spot.w j) := .step front (.refl _)
      exact ⟨sh,e ▸ one.due held.due,e ▸ one.ahead held.ahead,e ▸ one.meant supplied.loader.lists held.meant,g⟩
    have still : ∀ (_ : ∀ m id, j ≠ .member m id), good (({s2 with queue := js}).step spot.w j) d2.load := fun no => by
      have grows := PeQueue.grows_step spot.w {s2 with queue := js} j no
      exact supplied.loader.later held.good grows.defined grows.needed grows.pulled
    have popped : ∀ loaded, loaded.filterMap spot.member = s2.loaded.filterMap spot.member →
        Shows spot {q2 with tasks := ts} {s2 with queue := js, loaded} := fun loaded e =>
      ⟨shows.defined,shows.needed,shows.provider,shows.settled,rest,shows.read,shows.sound,shows.plain,shows.pulled,by rw [e]; exact shows.order,shows.anti,shows.noted⟩
    cases stands with
    | @object i p fresh reads alone new =>
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      obtain ⟨⟨r2,q3⟩,parse,one⟩ := bind_ok.mp one
      cases r2 with
      | Err e => obtain ⟨_,b,one⟩ := bind_ok.mp one; cases same b; obtain ⟨_,_,one⟩ := bind_ok.mp one; cases same one; intro u bad; exact (residual_err ‹_› bad).elim
      | Ok _ =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      have after := parse_ok wide reads.plain reads.spelt parse (popped (s2.loaded ++ [.file i]) (by simp [Place.member,alone]))
      refine ⟨kept,_,on rfl,holds rfl ?_ (still (by simp))⟩
      cases fresh with
      | none => rw [reads.reads] at after; exact after
      | some f =>
        rw [PeQueue.News.take (s := {s2 with queue := js, loaded := s2.loaded ++ [.file i]}) (held.due.other rfl rfl rfl rfl) (held.ahead.front front (new f rfl))] at after
        exact after
    | @imports i p reads alone =>
      obtain ⟨⟨r2,q3⟩,parse,one⟩ := bind_ok.mp one
      cases r2 with
      | Err e => obtain ⟨_,b,one⟩ := bind_ok.mp one; cases same b; obtain ⟨_,_,one⟩ := bind_ok.mp one; cases same one; intro u bad; exact (residual_err ‹_› bad).elim
      | Ok _ =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      have after := parse_ok wide reads.plain reads.spelt parse (popped (s2.loaded ++ [.file i]) (by simp [Place.member,alone]))
      rw [reads.reads] at after
      exact ⟨kept,_,on rfl,holds rfl after (still (by simp))⟩
    | @loaded i m p reads whole =>
      obtain ⟨v,push,one⟩ := bind_ok.mp one
      have push := PartialLoop.pushed _ push
      obtain ⟨⟨r2,q3⟩,parse,one⟩ := bind_ok.mp one
      cases r2 with
      | Err e => obtain ⟨_,b,one⟩ := bind_ok.mp one; cases same b; obtain ⟨_,_,one⟩ := bind_ok.mp one; cases same one; intro u bad; exact (residual_err ‹_› bad).elim
      | Ok _ =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      have before : Shows spot {q2 with tasks := ts, selection := {q2.selection with order := v}} {s2 with queue := js, loaded := s2.loaded ++ [.file i]} :=
        ⟨shows.defined,shows.needed,shows.provider,shows.settled,rest,shows.read,shows.sound,shows.plain,shows.pulled,by
          show v.val.map plainly = (s2.loaded ++ [PeQueue.Job.file i]).filterMap spot.member
          rw [push,List.map_append,shows.order,List.filterMap_append]
          simp [Place.member,whole],shows.anti,shows.noted⟩
      have after := parse_ok wide reads.plain reads.spelt parse before
      rw [reads.reads] at after
      exact ⟨kept,_,on rfl,holds rfl after (still (by simp))⟩
    | library l =>
      obtain ⟨o,call,one⟩ := bind_ok.mp one
      have lookups : d2.lookups = d.lookups := kept.1
      have is := supplied.library l o (by rw [← lookups]; exact call)
      have before := popped s2.loaded rfl
      cases o with
      | none =>
        cases same one
        refine ⟨kept,_,on rfl,holds rfl ?_ (still (by simp))⟩
        show Shows spot _ ((spot.w.index l.val).foldl State.offer _)
        rw [is]; exact before
      | some library =>
        obtain ⟨q3,read,one⟩ := bind_ok.mp one
        cases same one
        rw [← lookups] at is
        exact ⟨kept,_,on rfl,holds rfl (read_library_ok is read before) (still (by simp))⟩
    | member m reason =>
      obtain ⟨⟨b1,sel⟩,begin_,one⟩ := bind_ok.mp one
      obtain ⟨is,before⟩ := begin_ok (by rw [kept.2.1]; exact supplied.banned) (q := {q2 with tasks := ts}) begin_ (popped s2.loaded rfl)
      have step : ({s2 with queue := js}).step spot.w (.member (plainly m) reason.val) = if s2.pulled (plainly m) then {s2 with queue := js} else
          ({s2 with queue := js, pulled := PeQueue.mark s2.pulled (plainly m), loaded := s2.loaded ++ [PeQueue.Job.member (plainly m) reason.val]}).take (spot.w.member (plainly m)) := rfl
      dsimp only at is before
      cases old : s2.pulled (plainly m) with
      | true =>
        rw [old] at is before
        subst is
        cases same one
        have e : ({s2 with queue := js} : State) = ({s2 with queue := js}).step spot.w (.member (plainly m) reason.val) := by rw [step,old]; rfl
        exact ⟨kept,_,on e,holds e before (supplied.loader.later held.good (fun _ h => h) (fun _ h => h) rfl)⟩
      | false =>
      rw [old] at is before
      rw [ite_eq_right Bool.false_ne_true] at before
      subst is
      obtain ⟨⟨r2,d3,bk3⟩,load,one⟩ := bind_ok.mp one
      cases r2 with
      | Err e => obtain ⟨_,b,one⟩ := bind_ok.mp one; cases same b; obtain ⟨_,_,one⟩ := bind_ok.mp one; cases same one; intro u bad; exact (residual_err ‹_› bad).elim
      | Ok l =>
      obtain ⟨kept3,g,right⟩ := load_ok supplied.loader load (s := {s2 with queue := js}) (supplied.loader.later held.good (fun _ h => h) (fun _ h => h) rfl) old
        (held.meant.queued _ _ (front ▸ List.mem_cons_self)) before
      have kept : Same d d3 := kept.trans kept3
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      obtain ⟨⟨r3,q3⟩,finish,one⟩ := bind_ok.mp one
      cases r3 with
      | Err e => obtain ⟨_,b,one⟩ := bind_ok.mp one; cases same b; obtain ⟨_,_,one⟩ := bind_ok.mp one; cases same one; intro u bad; exact (residual_err ‹_› bad).elim
      | Ok _ =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨q4,exports,one⟩ := bind_ok.mp one
      cases same one
      have after := finish_ok wide right.plain right.spelt finish before
      rw [PeQueue.News.take (s := {s2 with queue := js, pulled := PeQueue.mark s2.pulled (plainly m), loaded := s2.loaded ++ [.member (plainly m) reason.val]})
        (held.due.other rfl rfl rfl rfl) right.news] at after
      cases note_exports_ok (by rw [kept.2.2]; exact supplied.late) exports
      refine ⟨kept,_,on (by rw [step,old]; rfl),holds (by rw [step,old]; rfl) after ?_⟩
      have grows := PeQueue.grows_take {s2 with queue := js, pulled := PeQueue.mark s2.pulled (plainly m), loaded := s2.loaded ++ [.member (plainly m) reason.val]} (spot.w.member (plainly m))
      exact supplied.loader.later g grows.defined grows.needed grows.pulled
#print axioms run_ok

end PeQueueRust
