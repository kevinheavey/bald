import PeQueueLibrary

/-! Bald's queue for `lld-link` runs until it is empty (`Drain::run`) and does what the model says. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member)

theorem plainly_inj {m n : Std.Usize × Std.U64} (h : plainly m = plainly n) : m = n := by
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := n
  obtain ⟨one,two⟩ := Prod.mk.inj h
  exact Prod.ext (UScalar.eq_of_val_eq one) (UScalar.eq_of_val_eq two)

theorem member_eq (x y : Std.Usize × Std.U64) :
    (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64).partialEqInst.eq x y = ok (decide (x = y)) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [core.tuple.PartialEqPair.eq]
  by_cases e : a = c <;> by_cases f : b = d <;> simp [e,f]

/-- **`Selection::begin_member`** says whether the member is new, and then notes it. -/
theorem begin_ok {spot} {q : Queue} {sel : Selection} {s : State} {m : Std.Usize × Std.U64} {reason : Std.Usize} {banned} {b : Bool}
    (none_ : banned.keys = []) (h : Selection.begin_member q.selection m reason banned = ok (b,sel)) (shows : Shows spot q s) :
    b = !s.pulled (plainly m) ∧ Shows spot {q with selection := sel}
      (if s.pulled (plainly m) then s else {s with pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]}) := by
  unfold Selection.begin_member at h
  obtain ⟨n,_,h⟩ := bind_ok.mp h
  obtain ⟨b0,found,h⟩ := bind_ok.mp h
  have : b0 = false := by
    unfold std.collections.hash.set.HashSet.contains at found
    rw [none_] at found
    exact (same found).symm
  subst this
  obtain ⟨⟨b1,hs⟩,ins,h⟩ := bind_ok.mp h
  rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => member_eq y m] at ins
  have pulled := shows.pulled m
  by_cases old : m ∈ q.selection.pulled.keys
  · rw [ite_eq_left old] at ins
    obtain ⟨one,rfl⟩ := Prod.mk.inj (same ins)
    have : b1 = false := by rw [← one]; simp [old]
    subst this
    rw [decide_eq_true old] at pulled
    rw [pulled]
    obtain ⟨b2,_,h⟩ := bind_ok.mp h
    cases b2 with
    | true =>
      cases same h
      exact ⟨rfl,shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    | false =>
      obtain ⟨is,claim,h⟩ := bind_ok.mp h
      cases same h
      unfold bald_archive_extract.IdState.claim at claim
      obtain ⟨_,_,claim⟩ := bind_ok.mp claim
      cases same claim
      exact ⟨rfl,shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
  · rw [ite_eq_right old] at ins
    obtain ⟨one,rfl⟩ := Prod.mk.inj (same ins)
    have : b1 = true := by rw [← one]; simp [old]
    subst this
    rw [decide_eq_false old] at pulled
    rw [pulled]
    obtain ⟨v,push,h⟩ := bind_ok.mp h
    have push := PartialLoop.pushed _ push
    have marked : ∀ n, PeQueue.mark s.pulled (plainly m) (plainly n) = decide (n ∈ m :: q.selection.pulled.keys) := fun n => by
      simp only [PeQueue.mark,shows.pulled,List.mem_cons,Bool.decide_or]
      congr 1
      exact decide_eq_decide.mpr ⟨plainly_inj,fun e => by rw [e]⟩
    have order : v.val.map plainly = (s.loaded ++ [PeQueue.Job.member (plainly m) reason.val]).filterMap spot.member := by
      rw [push,List.map_append,shows.order,List.filterMap_append]; rfl
    -- Whatever is noted about the name.
    have all : ∀ suspects, Shows spot {q with selection := {q.selection with pulled := ⟨m :: q.selection.pulled.keys⟩, order := v, fetched := n, suspects}}
        {s with pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]} := fun _ =>
      ⟨shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,marked,order,shows.anti,shows.noted⟩
    obtain ⟨b2,_,h⟩ := bind_ok.mp h
    cases b2 with
    | false => cases same h; exact ⟨rfl,all _⟩
    | true =>
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨b3,_,h⟩ := bind_ok.mp h
      cases b3 with
      | false => cases same h; exact ⟨rfl,all _⟩
      | true =>
        obtain ⟨_,_,h⟩ := bind_ok.mp h
        cases same h; exact ⟨rfl,all _⟩

/-- **`Queue::finish_member`** reads the member. -/
theorem finish_ok (wide : System.Platform.numBits = 64) {spot} {q r : Queue} {s : State} {p : bald_pe_extract_steps.Parsed}
    {fresh : Option bald_pe_extract_fresh.Fresh} {reason : Std.Usize} {u} (plain : p.anti_dependencies.val = [])
    (spelt : ∀ x ∈ p.alternates.val, x.1.val.map (·.val) = spot.key x.2.1.val) (h : Queue.finish_member q p fresh reason = ok (.Ok u,r))
    (shows : Shows spot q s) : Shows spot r (s.take (readsOf p fresh)) := by
  unfold Queue.finish_member at h
  obtain ⟨⟨r1,q1⟩,parse,h⟩ := bind_ok.mp h
  cases r1 with
  | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  have shows := parse_ok wide plain spelt parse shows
  obtain ⟨b2,_,h⟩ := bind_ok.mp h
  cases b2 with
  | true => cases same h; exact shows
  | false =>
    obtain ⟨is,claim,h⟩ := bind_ok.mp h
    cases same h
    unfold bald_archive_extract.IdState.claim at claim
    obtain ⟨_,_,claim⟩ := bind_ok.mp claim
    cases same claim
    exact ⟨shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩

/-- Some steps of the model's queue. -/
inductive Steps (w : PeQueue.World) : State → State → Prop
  | refl (s : State) : Steps w s s
  | step {s t : State} {j js} (front : s.queue = j::js) (rest : Steps w (({s with queue := js}).step w j) t) : Steps w s t

theorem Steps.trans {w : PeQueue.World} {s t u : State} (h : Steps w s t) (k : Steps w t u) : Steps w s u := by
  induction h with
  | refl => exact k
  | step front _ ih => exact .step front (ih k)

theorem Steps.drains {w : PeQueue.World} {s t : State} (h : Steps w s t) (empty : t.queue = []) : State.Drains w s t := by
  induction h with
  | refl => exact .done empty
  | step front _ ih => exact .next front (ih empty)

variable {L I N C : Type} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
  {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)}

/-- What a run doesn't change. -/
def Same (d e : Drain L I N) : Prop := e.lookups = d.lookups ∧ e.banned = d.banned ∧ e.late_exports = d.late_exports

/-- What the run of the queue takes for granted, from the state `s0` on. -/
structure Supplied (spot : Place) (key : Nat → List Nat) (li : Load L C) (ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex))
    (ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)) (d0 : Drain L I N) (s0 : State) : Prop where
  banned : d0.banned.keys = []
  /-- No exports of members that are only known from an earlier walk. -/
  late : d0.late_exports.entries = []
  /-- What the libraries offer. -/
  library : ∀ slot o, ii.call d0.lookups.1 slot = ok o → match o with
    | none => spot.w.index slot.val = []
    | some l => Indexed key ni d0.lookups.2 slot l (spot.w.index slot.val)
  /-- What a member says to do, or what of it is new. -/
  loads : ∀ {d q m reason point out d' back s js}, Drain.impl.load li ii ni d q m reason point = ok (out,d',back) → Steps spot.w s0 s →
    s.queue = .member (plainly m) reason.val :: js →
    let begun : State := {s with queue := js, pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]}
    Shows spot q begun → Same d d' ∧ ∀ l, out = .Ok l → l.parsed.anti_dependencies.val = [] ∧
      (∀ x ∈ l.parsed.alternates.val, x.1.val.map (·.val) = spot.key x.2.1.val) ∧ begun.take (readsOf l.parsed l.fresh) = begun.take (spot.w.member (plainly m))
  /-- Taking many tasks at once does what taking them one by one does. -/
  many : ∀ {d q n b d' back q' n' s}, Drain.take_many li ii ni d q n = ok (b,d',back,q',n') → Shows spot q s → Steps spot.w s0 s →
    Same d d' ∧ ∃ s', Steps spot.w s s' ∧ Shows spot q' s'
  /-- What was worked out ahead for an object holds at its turn. -/
  ahead : ∀ {s i js p f}, Steps spot.w s0 s → s.queue = .file i :: js → Record spot.key p (spot.w.file i) → Stands spot (.file i) (.Object p (some f)) →
    (∃ q ts, Shows spot q s ∧ q.tasks = .Object p (some f) :: ts) → ∀ loaded,
      ({s with queue := js, loaded}).take (readsOf p (some f)) = ({s with queue := js, loaded}).take (spot.w.file i)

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

/-- **`Drain::run`: Bald's queue runs until it is empty, and what it did is what the model's queue does.** -/
theorem run_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {d d' : Drain L I N} {q r : Queue} {s0 : State} {point back u}
    (supplied : Supplied spot key li ii ni d s0) (h : Drain.run li ii ni d q point = ok (.Ok u,d',back,r)) (shows : Shows spot q s0) :
    Same d d' ∧ ∃ t, State.Drains spot.w s0 t ∧ Shows spot r t := by
  unfold Drain.run at h
  obtain ⟨⟨r1,d1,q1,b1⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold Drain.run_loop at ran
  refine PartialLoop.returns_any
    (fun x : (Drain L I N → L) × Drain L I N × Queue × Std.Usize => Same d x.2.1 ∧ ∃ s, Steps spot.w s0 s ∧ Shows spot x.2.2.1 s)
    (fun x : core.result.Result Unit anyhow.Error × Drain L I N × Queue × (Drain L I N → Drain L I N) =>
      ∀ u, x.1 = .Ok u → Same d x.2.1 ∧ ∃ t, State.Drains spot.w s0 t ∧ Shows spot x.2.2.1 t)
    ?_ ⟨⟨rfl,rfl,rfl⟩,s0,.refl _,shows⟩ ran u rfl
  rintro ⟨bk,d1,q1,n⟩ out ⟨kept,s,sofar,shows⟩ one
  dsimp only at kept shows one
  unfold Drain.run_loop.body at one
  obtain ⟨⟨b,d2,bk2,q2,n2⟩,many,one⟩ := bind_ok.mp one
  obtain ⟨kept2,s2,steps,shows⟩ := supplied.many many shows sofar
  have kept : Same d d2 := ⟨kept2.1.trans kept.1,kept2.2.1.trans kept.2.1,kept2.2.2.trans kept.2.2⟩
  have sofar := sofar.trans steps
  cases b with
  | true => cases same one; exact ⟨kept,s2,sofar,shows⟩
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
    show Shows spot ⟨[],q2.selection,q2.single,q2.patience⟩ s2
    rw [e]; exact shows
  | cons task ts =>
    rw [tasks] at one queue
    obtain ⟨j,js,stands,rest,front⟩ := List.forall₂_cons_right_iff.mp queue
    dsimp only [List.head?_cons,List.tail_cons] at one
    -- One step of the model.
    have on : ∀ {t}, t = ({s2 with queue := js}).step spot.w j → Steps spot.w s0 t := fun e => sofar.trans (.step front (e ▸ .refl _))
    have popped : ∀ loaded, loaded.filterMap spot.member = s2.loaded.filterMap spot.member →
        Shows spot {q2 with tasks := ts} {s2 with queue := js, loaded} := fun loaded e =>
      ⟨shows.defined,shows.needed,shows.provider,shows.settled,rest,shows.read,shows.sound,shows.plain,shows.pulled,by rw [e]; exact shows.order,shows.anti,shows.noted⟩
    cases stands with
    | @object i p fresh reads alone =>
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
      refine ⟨kept,_,on rfl,?_⟩
      cases fresh with
      | none => rw [reads.reads] at after; exact after
      | some f =>
        rw [supplied.ahead sofar front reads (.object reads alone) ⟨q2,ts,shows,tasks⟩] at after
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
      exact ⟨kept,_,on rfl,after⟩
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
      exact ⟨kept,_,on rfl,after⟩
    | library l =>
      obtain ⟨o,call,one⟩ := bind_ok.mp one
      have lookups : d2.lookups = d.lookups := kept.1
      have is := supplied.library l o (by rw [← lookups]; exact call)
      have before := popped s2.loaded rfl
      cases o with
      | none =>
        cases same one
        refine ⟨kept,_,on rfl,?_⟩
        show Shows spot _ ((spot.w.index l.val).foldl State.offer _)
        rw [is]; exact before
      | some library =>
        obtain ⟨q3,read,one⟩ := bind_ok.mp one
        cases same one
        rw [← lookups] at is
        exact ⟨kept,_,on rfl,read_library_ok is read before⟩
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
        exact ⟨kept,_,on (by rw [step,old]; rfl),before⟩
      | false =>
      rw [old] at is before
      rw [ite_eq_right Bool.false_ne_true] at before
      subst is
      obtain ⟨⟨r2,d3,bk3⟩,load,one⟩ := bind_ok.mp one
      obtain ⟨kept3,news⟩ := supplied.loads load sofar front before
      have kept : Same d d3 := ⟨kept3.1.trans kept.1,kept3.2.1.trans kept.2.1,kept3.2.2.trans kept.2.2⟩
      cases r2 with
      | Err e => obtain ⟨_,b,one⟩ := bind_ok.mp one; cases same b; obtain ⟨_,_,one⟩ := bind_ok.mp one; cases same one; intro u bad; exact (residual_err ‹_› bad).elim
      | Ok l =>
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
      obtain ⟨plain,spelt,news⟩ := news l rfl
      have after := finish_ok wide plain spelt finish before
      rw [news] at after
      cases note_exports_ok (by rw [kept.2.2]; exact supplied.late) exports
      exact ⟨kept,_,on (by rw [step,old]; rfl),after⟩
#print axioms begin_ok
#print axioms run_ok

end PeQueueRust
