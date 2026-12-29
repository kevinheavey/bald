import PeQueueRun
import PeQueueAsked

/-! One round over the fallback names (`fallback_round`): Bald sets those that the model sets. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Asked)

theorem contains_ok {s : std.collections.hash.set.HashSet Std.Usize} {x : Std.Usize} {b : Bool}
    (h : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s x = ok b) : b = decide (x ∈ s.keys) := by
  rw [std.collections.hash.set.HashSet.contains.spec _ _ _ _ id (fun _ _ => rfl) (fun _ => rfl)] at h
  rw [← same h]; simp

/-- The names that members were fetched for. -/
def reasons (l : List Task) : List Std.Usize := l.filterMap fun | .Member _ r => some r | _ => none

/-- What a set has after the elements that an iterator gives went in. -/
theorem extend_yields {S B I : Type} {hash : core.hash.Hash Std.Usize} {build : core.hash.BuildHasher S B} {it : core.iter.traits.iterator.Iterator I Std.Usize}
    {i : I} {xs : List Std.Usize} {s t : std.collections.hash.set.HashSet Std.Usize} (yields : it.Yields i xs)
    (h : std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend core.cmp.EqUsize hash build
      (core.iter.traits.collect.IntoIterator.Blanket it) s i = ok t) (y : Std.Usize) : decide (y ∈ t.keys) = (decide (y ∈ xs) || decide (y ∈ s.keys)) := by
  unfold std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  refine PartialLoop.returns_any
    (fun x : I × std.collections.hash.set.HashSet Std.Usize => ∃ seen rest, xs = seen ++ rest ∧ it.Yields x.1 rest ∧
      decide (y ∈ x.2.keys) = (decide (y ∈ seen) || decide (y ∈ s.keys)))
    (fun x => decide (y ∈ x.keys) = (decide (y ∈ xs) || decide (y ∈ s.keys))) ?_ ⟨[],xs,rfl,yields,by simp⟩ h
  rintro ⟨i,s'⟩ out ⟨seen,rest,rfl,yields,sofar⟩ one
  dsimp only at one sofar yields
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  cases yields with
  | nil stop =>
    cases same (stop.symm.trans next)
    cases same one
    rw [List.append_nil]; exact sofar
  | @cons _ t x rest step tail =>
    cases same (step.symm.trans next)
    obtain ⟨⟨b,s1⟩,ran,one⟩ := bind_ok.mp one
    cases same one
    refine ⟨seen ++ [x],rest,by simp,tail,?_⟩
    dsimp only
    rw [(insert_ok ran).2,sofar]
    simp only [List.mem_append,List.mem_singleton,Bool.decide_or]
    cases decide (y = x) <;> simp

theorem deque_yields {T : Type} (l : List T) : (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T).Yields l l := by
  induction l with
  | nil => exact .nil (t := ([] : List T)) rfl
  | cons x l ih => exact .cons (t := l) rfl ih

theorem extend_deque {S B : Type} {hash : core.hash.Hash Std.Usize} {build : core.hash.BuildHasher S B} {s t : std.collections.hash.set.HashSet Std.Usize}
    {l : List Task} (h : std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend core.cmp.EqUsize hash build
      (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorFilterMap
        (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Task)
        fallback_round.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared11TaskOptionUsize)) s ⟨l,()⟩ = ok t) (y : Std.Usize) :
    decide (y ∈ t.keys) = (decide (y ∈ reasons l) || decide (y ∈ s.keys)) :=
  extend_yields ((deque_yields l).filterMap _ _ _ (fun x _ => by cases x <;> rfl)) h y

/-- A reference only adds to the queue. -/
theorem reference_tasks {q r : Queue} {id : Std.Usize} {u} (h : Queue.reference q id = ok (.Ok u,r))
    (plain : ∀ id o, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize q.selection.ec_functions id = ok o → o = none) :
    ∃ more, r.tasks = q.tasks ++ more := by
  rw [Queue.reference] at h
  obtain ⟨b,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact ⟨[],by simp⟩
  obtain ⟨⟨r1,st⟩,_,h⟩ := bind_ok.mp h
  cases r1 with
  | Err e =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok b2 =>
  obtain ⟨cf,go,h⟩ := bind_ok.mp h
  cases same go
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨p,_,h⟩ := bind_ok.mp h
  obtain ⟨b1,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact ⟨[],by simp⟩
  obtain ⟨o,_,h⟩ := bind_ok.mp h
  cases o with
  | none =>
    obtain ⟨o1,ec,h⟩ := bind_ok.mp h
    cases plain _ _ ec
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h; exact ⟨[],by simp⟩
  | some m =>
    obtain ⟨p1,_,h⟩ := bind_ok.mp h
    obtain ⟨q1,fetch,h⟩ := bind_ok.mp h
    cases same h
    unfold Queue.fetch at fetch
    obtain ⟨_,_,fetch⟩ := bind_ok.mp fetch
    obtain ⟨_,push,fetch⟩ := bind_ok.mp fetch
    cases same push
    cases same fetch
    exact ⟨_,rfl⟩

/-- **`Selection::alternate_target`**: something defines the name, or a library that was read offers it. -/
theorem target_ok {sel : Selection} {id : Std.Usize} {b : Bool} (h : Selection.alternate_target sel id = ok b) (none_ : sel.anti_dependencies.keys = []) :
    b = (decide (bits sel.state.bits.val id.val &&& 1 ≠ 0) || provided sel.lazy id.val) := by
  unfold Selection.alternate_target at h
  obtain ⟨d,def_,h⟩ := bind_ok.mp h
  have def_ := is_defined_ok def_
  rw [← def_]
  cases d with
  | true =>
    obtain ⟨c,has,h⟩ := bind_ok.mp h
    have has := contains_ok has
    rw [none_] at has
    cases has
    exact (same h).symm
  | false =>
    obtain ⟨c,prov,h⟩ := bind_ok.mp h
    rw [← provides_ok prov]
    cases c with
    | false => exact (same h).symm
    | true =>
      obtain ⟨c,has,h⟩ := bind_ok.mp h
      have has := contains_ok has
      rw [none_] at has
      cases has
      exact (same h).symm

/-- The state in which Bald goes through the fallbacks. `i` tasks were looked at, and `known` has their names. -/
structure During (spot : Place) (W : Member → Prop) (q : Queue) (aliased known : std.collections.hash.set.HashSet Std.Usize) (i : Nat) (s : State) :
    Prop where
  shows : Shows spot q s
  aliased : ∀ id : Std.Usize, s.aliased id.val = decide (id ∈ aliased.keys)
  asked : Asked spot.w W (fun _ => False) s
  seen : ∀ r ∈ reasons (q.tasks.take i), r ∈ known.keys
  names : ∀ r ∈ known.keys, r ∈ reasons q.tasks
  within : i ≤ q.tasks.length

/-- A name has a member in Bald's queue if it has one in the model's. -/
theorem Shows.waiting {spot} {q : Queue} {s : State} (h : Shows spot q s) (r : Std.Usize) : r ∈ reasons q.tasks ↔ ∃ m, .member m r.val ∈ s.queue := by
  have := h.queue
  generalize q.tasks = ts at this
  generalize s.queue = js at this
  induction this with
  | nil => simp [reasons]
  | @cons j t js ts one _ ih =>
    cases one with
    | member m r' =>
      have head : r ∈ reasons (.Member m r' :: ts) ↔ r = r' ∨ r ∈ reasons ts := by simp [reasons]
      refine head.trans ((or_congr Iff.rfl ih).trans ?_)
      simp only [List.mem_cons,PeQueue.Job.member.injEq]
      constructor
      · rintro (rfl | ⟨m',h⟩)
        · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
        · exact ⟨m',.inr h⟩
      · rintro ⟨m',⟨_,e⟩ | h⟩
        · exact .inl (UScalar.eq_of_val_eq e)
        · exact .inr ⟨m',h⟩
    | _ => simpa [reasons] using ih

theorem refer_queue (s : State) (id : Nat) : ∃ more, (s.refer id).queue = s.queue ++ more := by
  unfold State.refer
  split
  · exact ⟨[],by simp⟩
  · dsimp only
    split
    · exact ⟨[],by simp⟩
    · split
      · exact ⟨_,rfl⟩
      · exact ⟨[],by simp⟩

theorem reasons_append (a b : List Task) : reasons (a ++ b) = reasons a ++ reasons b := List.filterMap_append

/-- **One fallback.** -/
theorem set_ok (wide : System.Platform.numBits = 64) {spot} {W : Member → Prop} {q : Queue} {hs hs1 : std.collections.hash.set.HashSet Std.Usize} {i : Std.Usize}
    {s : State} {a b : Std.Usize} {r c b0 b1 b2 b3}
    (h : fallback_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError.call_mut (true,q,hs,hs1,i) (a,b) = ok (r,c,b0,b1,b2,b3))
    (during : During spot W q hs hs1 i.val s) : ∀ v, r = .Ok v → v = s.ready a.val b.val ∧ ∃ q' hs' hs1' i', c = (true,q',hs',hs1',i') ∧
      During spot W q' hs' hs1' i'.val (if s.ready a.val b.val then s.alias a.val b.val else s) := by
  unfold fallback_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError.call_mut at h
  obtain ⟨d1,ref,h⟩ := bind_ok.mp h
  have ref := referenced_ok ref
  rw [← during.shows.defined,← during.shows.needed] at ref
  have quiet : s.ready a.val b.val = false → r = .Ok false → c = (true,q,hs,hs1,i) → ∀ v, r = .Ok v → v = s.ready a.val b.val ∧ ∃ q' hs' hs1' i',
      c = (true,q',hs',hs1',i') ∧ During spot W q' hs' hs1' i'.val (if s.ready a.val b.val then s.alias a.val b.val else s) := by
    rintro no rfl rfl v e
    cases e
    rw [no]
    exact ⟨rfl,_,_,_,_,rfl,during⟩
  cases d1 with
  | false =>
    cases same h
    refine quiet ?_ rfl rfl
    cases n : s.needed a.val with
    | false => simp [State.ready,n]
    | true =>
      cases d : s.defined a.val with
      | false => rw [d,n] at ref; cases ref
      | true => simp [State.ready,State.closed,d]
  | true =>
  obtain ⟨d,n⟩ : s.defined a.val = false ∧ s.needed a.val = true := by
    cases d : s.defined a.val <;> cases n : s.needed a.val <;> rw [d,n] at ref <;> first | exact ⟨rfl,rfl⟩ | cases ref
  obtain ⟨d2,al,h⟩ := bind_ok.mp h
  have al := contains_ok al
  rw [← during.aliased] at al
  cases d2 with
  | true =>
    cases same h
    refine quiet ?_ rfl rfl
    have : s.closed a.val = true := by unfold State.closed; rw [d,← al]; rfl
    unfold State.ready; rw [n,this]; rfl
  | false =>
  have open_ : s.closed a.val = false := by unfold State.closed; rw [d,← al]; rfl
  -- Its member may be on the way.
  obtain ⟨tasks,range,h⟩ := bind_ok.mp h
  have range : tasks = q.tasks.drop i.val := by
    unfold alloc.collections.vec_deque.VecDeque.range at range
    obtain ⟨_,e,range⟩ := bind_ok.mp range
    cases same e
    obtain ⟨_,e,range⟩ := bind_ok.mp range
    cases same e
    dsimp only at range
    split at range
    · rw [← same range,List.take_length]
    · simp at range
  subst range
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨hs2,more,h⟩ := bind_ok.mp h
  have more := extend_deque more
  obtain ⟨i2,len,h⟩ := bind_ok.mp h
  have len : i2.val = q.tasks.length := by
    unfold alloc.collections.vec_deque.VecDeque.len at len
    split at len
    · rw [← same len]; rfl
    · simp at len
  have all : ∀ y, y ∈ hs2.keys ↔ y ∈ reasons q.tasks := fun y => by
    have m := more y
    have parts : reasons q.tasks = reasons (q.tasks.take i.val) ++ reasons (q.tasks.drop i.val) := by
      rw [← reasons_append,List.take_append_drop]
    rw [parts,List.mem_append]
    constructor
    · intro y1
      rw [decide_eq_true y1] at m
      rcases (Bool.or_eq_true ..).mp m.symm with x | x
      · exact .inr (of_decide_eq_true x)
      · have := during.names y (of_decide_eq_true x)
        rwa [parts,List.mem_append] at this
    · rintro (x | x)
      · have := during.seen y x
        rw [decide_eq_true this,Bool.or_true] at m
        exact of_decide_eq_true m
      · rw [decide_eq_true x,Bool.true_or] at m
        exact of_decide_eq_true m
  -- The state with these names noted.
  have noted : ∀ {q'}, Shows spot q' s → q'.tasks = q.tasks → During spot W q' hs hs2 i2.val s := fun sh t =>
    ⟨sh,during.aliased,during.asked,fun r mem => (all r).mpr (by rw [len,t,List.take_length] at mem; exact mem),fun r mem => by rw [t]; exact (all r).mp mem,
      by rw [len,t]⟩
  obtain ⟨d3,wait,h⟩ := bind_ok.mp h
  have wait := contains_ok wait
  have offered : d3 = (s.provider a.val).isSome := by
    rw [wait,Bool.eq_iff_iff,decide_eq_true_iff,all a,during.shows.waiting,during.asked.waits n open_]
  cases d3 with
  | true =>
    cases same h
    rintro v e; cases e
    have no : s.ready a.val b.val = false := by
      cases p : s.provider a.val with
      | none => rw [p] at offered; cases offered
      | some _ => simp [State.ready,p]
    rw [no]
    exact ⟨rfl,_,_,_,_,rfl,noted during.shows rfl⟩
  | false =>
  have none_ : s.provider a.val = none := by simpa using offered.symm
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨p,grow,h⟩ := bind_ok.mp h
  obtain ⟨spill,words,_⟩ := grow_ok grow
  have offersAt : ∀ a, offers p a = offers q.selection.lazy a := fun a => by simp only [offers,spill,words]
  have settledAt_ : ∀ a, settledAt p a = settledAt q.selection.lazy a := fun a => by simp only [settledAt,words]
  have sound : Sound p := fun a => by rw [offersAt]; simp only [provided,words]; exact during.shows.sound a
  have grown : Shows spot {q with selection := {q.selection with lazy := p}} s :=
    during.shows.relisted (fun a => by rw [offersAt]; exact during.shows.provider a) (fun a => by rw [settledAt_]; exact during.shows.settled a) sound
  obtain ⟨d4,target,h⟩ := bind_ok.mp h
  have target : d4 = (s.defined b.val || (s.provider b.val).isSome) := by
    rw [target_ok target grown.anti,grown.defined,grown.provider,sound]
  have ready : s.ready a.val b.val = (s.closed b.val || (s.provider b.val).isSome) := by simp [State.ready,n,open_,none_]
  -- The name gets the fallback.
  have set_ : ∀ {hs3 : std.collections.hash.set.HashSet Std.Usize} {p1 q1 u}, (∀ y, decide (y ∈ hs3.keys) = (decide (y = a) || decide (y ∈ hs.keys))) →
      Providers.settle p a = ok p1 → Queue.reference {q with selection := {q.selection with lazy := p1}} b = ok (.Ok u,q1) →
        During spot W q1 hs3 hs2 i2.val (s.alias a.val b.val) := by
    intro hs3 p1 q1 u ins settle ref
    obtain ⟨o1,o2⟩ := settle_offers settle
    have before : Shows spot {q with selection := {q.selection with lazy := p1}}
        {s with aliased := PeQueue.mark s.aliased a.val, settled := PeQueue.mark s.settled a.val} := by
      have := grown.relisted (p := p1) (provider := s.provider) (settled := PeQueue.mark s.settled a.val)
        (fun x => by rw [o1]; exact grown.provider x) (fun x => by rw [o2,← grown.settled]; rfl) (settle_sound settle grown.sound)
      exact ⟨this.defined,this.needed,this.provider,this.settled,this.queue,this.read,this.sound,this.plain,this.pulled,this.order,this.anti,this.noted⟩
    obtain ⟨more,tasks⟩ := reference_tasks ref before.plain
    have tasks : q1.tasks = q.tasks ++ more := tasks
    refine ⟨reference_ok wide ref before,fun id => ?_,during.asked.alias a.val b.val,fun r mem => ?_,fun r mem => ?_,?_⟩
    · have : (s.alias a.val b.val).aliased = PeQueue.mark s.aliased a.val := (PeQueue.refers_same [b.val] _).2.1
      rw [this,ins,← during.aliased]
      simp only [PeQueue.mark,usize_eq]
    · rw [tasks,len,List.take_append_length] at mem
      exact (all r).mpr mem
    · rw [tasks,reasons_append]
      exact List.mem_append_left _ ((all r).mp mem)
    · rw [tasks,len,List.length_append]; omega
  have closed : s.closed b.val = (s.defined b.val || s.aliased b.val) := rfl
  -- What happens in both cases in which it does.
  have finish : s.ready a.val b.val = true → ∀ {hs3 : std.collections.hash.set.HashSet Std.Usize} {p1 q1 r1 z}, (∀ y, decide (y ∈ hs3.keys) = (decide (y = a) || decide (y ∈ hs.keys))) →
      Providers.settle p a = ok p1 → Queue.reference {q with selection := {q.selection with lazy := p1}} b = ok (r1,q1) →
        (∀ u, r1 = .Ok u → r = .Ok true ∧ c = (true,q1,hs3,hs2,i2)) → (∀ e, r1 = .Err e → r = .Err z) →
          ∀ v, r = .Ok v → v = s.ready a.val b.val ∧ ∃ q' hs' hs1' i', c = (true,q',hs',hs1',i') ∧
            During spot W q' hs' hs1' i'.val (if s.ready a.val b.val then s.alias a.val b.val else s) := by
    intro yes hs3 p1 q1 r1 z ins settle ref good bad v e
    cases r1 with
    | Err x => rw [bad x rfl] at e; cases e
    | Ok u =>
      obtain ⟨rfl,rfl⟩ := good u rfl
      cases e
      rw [yes]
      exact ⟨rfl,_,_,_,_,rfl,set_ ins settle ref⟩
  cases d4 with
  | true =>
    obtain ⟨⟨_,hs3⟩,ins,h⟩ := bind_ok.mp h
    obtain ⟨p1,settle,h⟩ := bind_ok.mp h
    obtain ⟨⟨r1,q1⟩,ref,h⟩ := bind_ok.mp h
    have yes : s.ready a.val b.val = true := by
      rw [ready,closed]
      cases x : s.defined b.val <;> cases y : (s.provider b.val).isSome <;> simp [x,y] at target ⊢
    cases r1 with
    | Ok u =>
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      cases same h
      exact finish (z := default) yes (insert_ok ins).2 settle ref (fun _ _ => ⟨rfl,rfl⟩) (fun _ e => nomatch e)
    | Err x =>
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      obtain ⟨r2,e,h⟩ := bind_ok.mp h
      cases same h
      exact fun v is => (residual_err e is).elim
  | false =>
  obtain ⟨d5,al2,h⟩ := bind_ok.mp h
  have al2 := contains_ok al2
  rw [← during.aliased] at al2
  cases d5 with
  | true =>
    have yes : s.ready a.val b.val = true := by rw [ready,closed,← al2]; simp
    obtain ⟨⟨_,hs3⟩,ins,h⟩ := bind_ok.mp h
    obtain ⟨p1,settle,h⟩ := bind_ok.mp h
    obtain ⟨⟨r1,q1⟩,ref,h⟩ := bind_ok.mp h
    cases r1 with
    | Ok u =>
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      cases same h
      exact finish (z := default) yes (insert_ok ins).2 settle ref (fun _ _ => ⟨rfl,rfl⟩) (fun _ e => nomatch e)
    | Err x =>
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      obtain ⟨r2,e,h⟩ := bind_ok.mp h
      cases same h
      exact fun v is => (residual_err e is).elim
  | false =>
    cases same h
    rintro v e; cases e
    have no : s.ready a.val b.val = false := by
      rw [ready,closed,← al2]
      cases x : s.defined b.val <;> cases y : (s.provider b.val).isSome <;> simp [x,y] at target ⊢
    rw [no]
    exact ⟨rfl,_,_,_,_,rfl,noted grown rfl⟩

/-- Whether a pass over the fallbacks sets any. -/
def fell : State → List (Nat × Nat) → Bool
  | _, [] => false
  | s, p::ps => s.ready p.1 p.2 || fell (if s.ready p.1 p.2 then s.alias p.1 p.2 else s) ps

theorem fallbacks_append (s : State) (a : List (Nat × Nat)) (p : Nat × Nat) : s.fallbacks (a ++ [p]) =
    if (s.fallbacks a).ready p.1 p.2 then (s.fallbacks a).alias p.1 p.2 else s.fallbacks a := by
  unfold State.fallbacks; rw [List.foldl_append]; rfl

theorem fell_append (a : List (Nat × Nat)) (p : Nat × Nat) : ∀ s : State, fell s (a ++ [p]) = (fell s a || (s.fallbacks a).ready p.1 p.2) := by
  induction a with
  | nil => intro s; simp [fell,State.fallbacks]
  | cons b a ih => intro s; rw [List.cons_append]; simp only [fell,ih,Bool.or_assoc]; rfl

/-- What `set` is for `visit_all` and `visit_changed`. -/
abbrev setter := fallback_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError (σ := σ)

/-- What a pass over the fallbacks says and leaves. -/
def Passed (spot : Place) (W : Member → Prop) (l : List (Nat × Nat)) (s : State) (v : Bool) (c : fallback_round.closure) : Prop :=
  v = fell s l ∧ ∃ q' hs' hs1' i', c = (true,q',hs',hs1',i') ∧ During spot W q' hs' hs1' i'.val (s.fallbacks l)

/-- **`Rounds::visit_all`** calls `set` for all fallbacks in order. `P` holds after those seen; its flag says whether `set` said yes. -/
theorem visit_all {C : Type} {set : core.ops.function.FnMut C (Std.Usize × Std.Usize) (core.result.Result Bool anyhow.Error)}
    {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {c0 c : C} {v} (P : List (Nat × Nat) → Bool → C → Prop) (start : P [] false c0)
    (step : ∀ {seen f c c' v} {a b : Std.Usize}, P seen f c → set.call_mut c (a,b) = ok (.Ok v,c') → P (seen ++ [(a.val,b.val)]) (f || v) c')
    (h : bald_pe_extract_fresh.rounds.Rounds.visit_all set rounds c0 = ok (.Ok v,rounds',c)) :
    rounds'.declared = rounds.declared ∧ P (pairs rounds.declared.val) v c := by
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_all at h
  obtain ⟨v0,clear,h⟩ := bind_ok.mp h
  have clear : v0.val = [] := by rw [← same clear]; rfl
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨⟨r1,v1,c1⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  refine ⟨rfl,?_⟩
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_all_loop at ran
  refine PartialLoop.returns_any
    (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Slice Std.U8 × (Std.Usize × Std.Usize))) × alloc.vec.Vec Std.Usize × C =>
      ∃ seen rest, rounds.declared.val = seen ++ rest ∧ rest = x.1.iter.slice.val.drop x.1.iter.i ∧ P (pairs seen) (decide (x.2.1.val ≠ [])) x.2.2)
    (fun x : core.result.Result Bool anyhow.Error × alloc.vec.Vec Std.Usize × C => ∀ v, x.1 = .Ok v → P (pairs rounds.declared.val) v x.2.2)
    ?_ ⟨[],_,rfl,by rw [List.drop_zero]; exact (deref_val _).symm,by simpa [clear,pairs] using start⟩ ran v rfl
  rintro ⟨it,vs,cl⟩ out ⟨seen,rest,all,left_,now⟩ one
  dsimp only at one left_ now
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_all_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next at one
  obtain ⟨⟨o,it1⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨⟨o1,i1⟩,inner,next⟩ := bind_ok.mp next
  obtain ⟨slice,no,yes⟩ := PartialLoop.next_element _ inner
  cases o1 with
  | none =>
    cases same next
    obtain ⟨b,empty,one⟩ := bind_ok.mp one
    cases same one
    have : rest = [] := by rw [left_]; exact List.drop_of_length_le (no rfl).1
    subst this
    rw [List.append_nil] at all
    rintro v e; cases e
    dsimp only
    rw [all]
    convert now using 1
    rw [← same empty]
    by_cases x : vs.val = [] <;> simp [x]
  | some x =>
    obtain ⟨n,_,next⟩ := bind_ok.mp next
    cases same next
    obtain ⟨at_,step_⟩ := yes x rfl
    obtain ⟨nm,a,b⟩ := x
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp at_
    have cut : rest = (nm,a,b) :: i1.slice.val.drop i1.i := by
      rw [left_,List.drop_eq_getElem_cons lt,at_]
      dsimp only at slice step_
      rw [slice,step_]
    obtain ⟨⟨r2,c2⟩,call,one⟩ := bind_ok.mp one
    cases r2 with
    | Err x =>
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same one
      exact fun v is => (residual_err e is).elim
    | Ok d =>
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      have after := step now call
      have grown : pairs (seen ++ [(nm,a,b)]) = pairs seen ++ [(a.val,b.val)] := by simp [pairs]
      cases d with
      | true =>
        obtain ⟨vs1,push,one⟩ := bind_ok.mp one
        cases same one
        refine ⟨seen ++ [(nm,a,b)],_,by rw [all,cut]; simp,rfl,?_⟩
        rw [grown]
        simpa [PartialLoop.pushed _ push] using after
      | false =>
        cases same one
        refine ⟨seen ++ [(nm,a,b)],_,by rw [all,cut]; simp,rfl,?_⟩
        rw [grown]
        rwa [Bool.or_false] at after

/-- All fallbacks in order, for `fallback_round`. -/
theorem visit_ok (wide : System.Platform.numBits = 64) {spot} {W : Member → Prop} {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {q : Queue}
    {hs hs1 : std.collections.hash.set.HashSet Std.Usize} {i : Std.Usize} {s : State} {c v}
    (h : bald_pe_extract_fresh.rounds.Rounds.visit_all setter rounds (true,q,hs,hs1,i) = ok (.Ok v,rounds',c)) (during : During spot W q hs hs1 i.val s) :
    rounds'.declared = rounds.declared ∧ Passed spot W (pairs rounds.declared.val) s v c := by
  refine visit_all (P := fun seen f c => Passed spot W seen s f c) ⟨rfl,_,_,_,_,rfl,during⟩ ?_ h
  rintro seen f c c' v a b ⟨is,q',hs',hs1',i',rfl,now⟩ call
  unfold setter fallback_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError core.ops.function.FnMut.dropBack at call
  obtain ⟨⟨_,_,_,_,_,_⟩,call,e⟩ := bind_ok.mp call
  cases same e
  obtain ⟨said,q2,hs2,hs3,i2,rfl,after⟩ := set_ok wide call now v rfl
  refine ⟨by rw [fell_append,is,said],q2,hs2,hs3,i2,rfl,?_⟩
  rw [fallbacks_append]; exact after

/-- A member is fetched for an optional root if a library that was read has one. -/
def wish (s : State) (id : Nat) : State := if !s.defined id && (s.provider id).isSome then s.refer id else s

theorem wish_no {s : State} {id : Nat} (h : s.defined id = true ∨ s.provider id = none) : wish s id = s := by
  unfold wish; rcases h with h | h <;> simp [h]

theorem wish_yes {s : State} {id : Nat} {m : Member} (h : s.defined id = false) (k : s.provider id = some m) : wish s id = s.refer id := by
  unfold wish; simp [h,k]

theorem wish_aliased (s : State) (id : Nat) : (wish s id).aliased = s.aliased := by
  unfold wish; split
  · exact (PeQueue.refers_same [id] s).2.1
  · rfl

/-- **`reference_optional`** -/
theorem optional_ok (wide : System.Platform.numBits = 64) {spot} {l : Slice Std.Usize} {q r : Queue} {s : State} {u}
    (h : reference_optional q l = ok (.Ok u,r)) (shows : Shows spot q s) : Shows spot r ((names l.val).foldl wish s) := by
  unfold reference_optional at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  have start : it = ⟨l,0⟩ := (same start).symm
  subst start
  unfold reference_optional_loop at h
  refine PartialLoop.returns_any
    (fun x : core.slice.iter.Iter Std.Usize × Queue => ∃ seen, names l.val = seen ++ names (x.1.slice.val.drop x.1.i) ∧ Shows spot x.2 (seen.foldl wish s))
    (fun x : core.result.Result Unit anyhow.Error × Queue => ∀ u, x.1 = .Ok u → Shows spot x.2 ((names l.val).foldl wish s))
    ?_ ⟨[],by simp,shows⟩ h u rfl
  rintro ⟨i,q'⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one sofar all
  unfold reference_optional_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives_slice (·.val) next
  cases o with
  | none =>
    cases same one
    intro u _
    dsimp only
    rw [all,show names (i.slice.val.drop i.i) = [] from given,List.append_nil]
    exact sofar
  | some id =>
    have cut : names l.val = (seen ++ [id.val]) ++ names (i'.slice.val.drop i'.i) := by
      rw [all,show names (i.slice.val.drop i.i) = id.val :: names (i'.slice.val.drop i'.i) from given]; simp
    obtain ⟨b,def_,one⟩ := bind_ok.mp one
    have def_ := is_defined_ok def_
    rw [← sofar.defined] at def_
    cases b with
    | true =>
      cases same one
      refine ⟨_,cut,?_⟩
      dsimp only
      rw [List.foldl_append]
      rw [show [id.val].foldl wish (seen.foldl wish s) = seen.foldl wish s from wish_no (.inl def_.symm)]
      exact sofar
    | false =>
      obtain ⟨m,prov,one⟩ := bind_ok.mp one
      have prov := provider_ok wide prov
      rw [← sofar.provider] at prov
      cases m with
      | none =>
        cases same one
        refine ⟨_,cut,?_⟩
        dsimp only
        rw [List.foldl_append]
        rw [show [id.val].foldl wish (seen.foldl wish s) = seen.foldl wish s from wish_no (.inr prov.symm)]
        exact sofar
      | some m =>
        obtain ⟨⟨_,hs⟩,_,one⟩ := bind_ok.mp one
        obtain ⟨⟨r1,q1⟩,ref,one⟩ := bind_ok.mp one
        cases r1 with
        | Err x =>
          obtain ⟨_,e,one⟩ := bind_ok.mp one
          cases same e
          obtain ⟨_,e,one⟩ := bind_ok.mp one
          cases same one
          exact fun v is => (residual_err e is).elim
        | Ok _ =>
          obtain ⟨_,e,one⟩ := bind_ok.mp one
          cases same e
          cases same one
          refine ⟨_,cut,?_⟩
          have before : Shows spot {q' with selection := {q'.selection with optional := hs}} (seen.foldl wish s) :=
            ⟨sofar.defined,sofar.needed,sofar.provider,sofar.settled,sofar.queue,sofar.read,sofar.sound,sofar.plain,sofar.pulled,sofar.order,sofar.anti,sofar.noted⟩
          dsimp only
          rw [List.foldl_append]
          rw [show [id.val].foldl wish (seen.foldl wish s) = (seen.foldl wish s).refer id.val from wish_yes def_.symm prov.symm]
          exact reference_ok wide ref before

/-- **`reference_exports`** -/
theorem exports_ok (wide : System.Platform.numBits = 64) {spot} {q r : Queue} {s : State} {u}
    (h : reference_exports q = ok (.Ok u,r)) (shows : Shows spot q s) : Shows spot r ((names q.selection.exports.val).foldl State.refer s) := by
  unfold reference_exports at h
  obtain ⟨⟨v,v1⟩,take,h⟩ := bind_ok.mp h
  obtain ⟨_,empty,take⟩ := bind_ok.mp take
  cases same take
  have none_ : v1.val = [] := by cases same empty; rfl
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  have before : Shows spot {q with selection := {q.selection with exports := v1}} s :=
    ⟨shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,
      {shows.noted with exports := none_}⟩
  unfold reference_exports_loop at h
  refine PartialLoop.returns_any
    (fun x : alloc.vec.into_iter.IntoIter Std.Usize × Queue => ∃ seen, names q.selection.exports.val = seen ++ names x.1.val ∧
      Shows spot x.2 (seen.foldl State.refer s))
    (fun x : core.result.Result Unit anyhow.Error × Queue => ∀ u, x.1 = .Ok u → Shows spot x.2 ((names q.selection.exports.val).foldl State.refer s))
    ?_ ⟨[],by simp,before⟩ h u rfl
  rintro ⟨i,q'⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one sofar all
  unfold reference_exports_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  unfold alloc.vec.into_iter.IteratorIntoIter.next at next
  split at next
  · rename_i none_
    cases same next
    cases same one
    intro u _
    rw [none_] at all
    dsimp only
    rw [all]; simpa [names] using sofar
  · rename_i id rest some_
    cases same next
    have cut : names q.selection.exports.val = (seen ++ [id.val]) ++ names rest := by
      rw [all,some_]; simp [names]
    obtain ⟨⟨r1,q1⟩,ref,one⟩ := bind_ok.mp one
    cases r1 with
    | Err x =>
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same one
      exact fun v is => (residual_err e is).elim
    | Ok _ =>
      obtain ⟨_,e,one⟩ := bind_ok.mp one
      cases same e
      cases same one
      refine ⟨seen ++ [id.val],by rw [cut]; simp,?_⟩
      dsimp only
      rw [List.foldl_append]
      exact reference_ok wide ref sofar

/-- Going through the changed fallbacks only does what going through all does, if nothing else has changed since the last pass. -/
def Shortcut (spot : Place) (W : Member → Prop) : Prop :=
  ∀ {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {q hs hs1} {i : Std.Usize} {s c v}, rounds.quiet = true →
    bald_pe_extract_fresh.rounds.Rounds.visit_changed setter rounds (true,q,hs,hs1,i) = ok (.Ok v,rounds',c) → During spot W q hs hs1 i.val s →
      rounds'.declared = rounds.declared ∧ Passed spot W (pairs rounds.declared.val) s v c

/-- One round: exports, fallbacks and optional roots. -/
def turn (s : State) (exports : List Nat) (fallbacks : List (Nat × Nat)) (optional : List Nat) : State :=
  optional.foldl wish ((exports.foldl State.refer s).fallbacks fallbacks)

/-- **`fallback_round`**: the round is that of the model. -/
theorem round_ok (wide : System.Platform.numBits = 64) {spot} {W : Member → Prop} (short : Shortcut spot W) {q r : Queue}
    {hs hs' : std.collections.hash.set.HashSet Std.Usize} {optional : Slice Std.Usize} {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {s : State} {v}
    (h : fallback_round q hs (true,optional) rounds = ok (.Ok v,r,hs',rounds')) (shows : Shows spot q s) (asked : Asked spot.w W (fun _ => False) s)
    (aliased : ∀ id : Std.Usize, s.aliased id.val = decide (id ∈ hs.keys)) :
    ∃ b rounds1, Selection.begin q.selection rounds = ok (b,rounds1) ∧
      let t := turn s (names q.selection.exports.val) (pairs rounds1.declared.val) (names optional.val)
      Shows spot r t ∧ Asked spot.w W (fun _ => False) t ∧ (∀ id : Std.Usize, t.aliased id.val = decide (id ∈ hs'.keys)) ∧
        v.discovered = fell ((names q.selection.exports.val).foldl State.refer s) (pairs rounds1.declared.val) ∧ v.pending = !t.queue.isEmpty ∧
          rounds'.declared = rounds1.declared ∧ rounds'.quiet = t.queue.isEmpty := by
  unfold fallback_round at h
  obtain ⟨⟨b0,rounds1⟩,begin_,h⟩ := bind_ok.mp h
  refine ⟨b0,rounds1,begin_,?_⟩
  unfold turn
  dsimp only
  obtain ⟨⟨r1,q1⟩,exports,h⟩ := bind_ok.mp h
  cases r1 with
  | Err x =>
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err e rfl).elim
  | Ok _ =>
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  have one := exports_ok wide exports shows
  have asked1 := PeQueue.fold_asked (f := State.refer) (fun h a => h.refer a) (names q.selection.exports.val) asked
  have aliased1 : ((names q.selection.exports.val).foldl State.refer s).aliased = s.aliased := (PeQueue.refers_same _ s).2.1
  generalize (names q.selection.exports.val).foldl State.refer s = s1 at one asked1 aliased1 ⊢
  obtain ⟨known,e,h⟩ := bind_ok.mp h
  have empty : known.keys = [] := by rw [← same e]
  have during : During spot W q1 hs known (0#usize : Std.Usize).val s1 :=
    ⟨one,fun id => by rw [aliased1]; exact aliased id,asked1,fun r m => by simp [reasons] at m,fun r m => by rw [empty] at m; simp at m,Nat.zero_le _⟩
  obtain ⟨⟨r2,rounds2,c⟩,next,h⟩ := bind_ok.mp h
  cases r2 with
  | Err x =>
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err e rfl).elim
  | Ok d =>
  have passed : rounds2.declared = rounds1.declared ∧ Passed spot W (pairs rounds1.declared.val) s1 d c := by
    unfold bald_pe_extract_fresh.rounds.Rounds.next at next
    split at next
    · rename_i quiet
      dsimp only at next
      split at next
      · exact visit_ok wide next during
      · exact short quiet next during
    · exact visit_ok wide next during
  obtain ⟨kept,is,q2,hs2,hs3,i2,rfl,after⟩ := passed
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨⟨r3,q3⟩,opt,h⟩ := bind_ok.mp h
  cases r3 with
  | Err x =>
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err e rfl).elim
  | Ok _ =>
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨b1,e,h⟩ := bind_ok.mp h
  cases same e
  cases same h
  have two := optional_ok wide opt after.shows
  have waits : r.tasks.isEmpty = ((names optional.val).foldl wish (s1.fallbacks (pairs rounds1.declared.val))).queue.isEmpty := by
    have := two.queue.length_eq
    rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,this]
  refine ⟨two,?_,fun id => ?_,is,by
    rw [← waits]
    show decide (¬List.isEmpty r.tasks = true) = !List.isEmpty r.tasks
    cases List.isEmpty r.tasks <;> rfl,kept,waits⟩
  · exact PeQueue.fold_asked (f := wish) (fun h a => by unfold wish; split; exact h.refer a; exact h) _ after.asked
  · have : ((names optional.val).foldl wish (s1.fallbacks (pairs rounds1.declared.val))).aliased = (s1.fallbacks (pairs rounds1.declared.val)).aliased :=
      PeQueue.fold_same State.aliased wish_aliased _ _
    show ((names optional.val).foldl wish (s1.fallbacks (pairs rounds1.declared.val))).aliased id.val = _
    rw [this]; exact after.aliased id

#print axioms set_ok
#print axioms round_ok

end PeQueueRust
