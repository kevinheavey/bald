import PeQueueObjects
import PeQueueTogether

/-! Bald takes the libraries that are queued next to each other together (`take_libraries`), if they are large, and several tasks at once in general (`take_many`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Steps)

/-- **`next_libraries`** finds the libraries at the front. -/
theorem next_libraries_ok {tasks : List Task} {slots : alloc.vec.Vec Std.Usize} (h : next_libraries tasks = ok slots) : ∃ rest, tasks = slots.val.map Task.Library ++ rest := by
  unfold next_libraries at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  unfold next_libraries_loop at h
  refine PartialLoop.returns (fun x : List Task × alloc.vec.Vec Std.Usize => tasks = x.2.val.map Task.Library ++ x.1)
    (fun y : alloc.vec.Vec Std.Usize => ∃ rest, tasks = y.val.map Task.Library ++ rest) ?_ (by simp [alloc.vec.Vec.new]) h
  rintro ⟨ts,v⟩ r here run
  dsimp only at here run
  unfold next_libraries_loop.body at run
  obtain ⟨⟨o,ts1⟩,next,run⟩ := bind_ok.mp run
  cases same next
  cases ts with
  | nil => cases same run; exact ⟨_,here⟩
  | cons task ts =>
  dsimp only [List.head?_cons,List.tail_cons] at run
  cases task with
  | Object => cases same run; exact ⟨_,here⟩
  | Imports => cases same run; exact ⟨_,here⟩
  | Member => cases same run; exact ⟨_,here⟩
  | Loaded => cases same run; exact ⟨_,here⟩
  | Library slot =>
    obtain ⟨v1,push,run⟩ := bind_ok.mp run
    cases same run
    dsimp only
    rw [PartialLoop.pushed _ push,here]; simp

theorem stands_libraries {spot : Place} : ∀ {xs : List Std.Usize} {ts : List Task} {js : List PeQueue.Job}, List.Forall₂ (Stands spot) js (xs.map Task.Library ++ ts) →
    ∃ rest, js = (names xs).map .library ++ rest
  | [], ts, js, h => ⟨js,rfl⟩
  | x::xs, ts, js, h => by
    obtain ⟨j,js',one,more,rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨rest,rfl⟩ := stands_libraries more
    cases one
    exact ⟨rest,rfl⟩

variable {L I N C : Type} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
  {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)}

/-- Those of the libraries that have names. -/
theorem libraries_ok {spot : Place} {key : Nat → List Nat} {lookups : I × N} {slots : alloc.vec.Vec Std.Usize} {libraries : alloc.vec.Vec (Std.Usize × bald_pe_library_index.LibraryIndex)}
    (library : ∀ slot o, ii.call lookups.1 slot = ok o → match o with
      | none => spot.w.index slot.val = []
      | some l => Indexed key ni lookups.2 slot l (spot.w.index slot.val))
    (h : take_libraries_loop ii ⟨slots.deref,0⟩ lookups.1 (alloc.vec.Vec.new _) = ok libraries) :
    (∀ x ∈ libraries.val, Indexed key ni lookups.2 x.1 x.2 (spot.w.index x.1.val)) ∧ (libraries.val.flatMap fun x => spot.w.index x.1.val) = (names slots.val).flatMap spot.w.index := by
  unfold take_libraries_loop at h
  have whole : ForLoops.left (⟨slots.deref,0⟩ : core.slice.iter.Iter Std.Usize) = slots.val := by rw [← deref_val slots]; simp [ForLoops.left]
  rw [← whole]
  refine ForLoops.over (rem := ForLoops.left)
    (inv := fun seen (t : alloc.vec.Vec (Std.Usize × bald_pe_library_index.LibraryIndex)) => (∀ x ∈ t.val, Indexed key ni lookups.2 x.1 x.2 (spot.w.index x.1.val)) ∧
      (t.val.flatMap fun x => spot.w.index x.1.val) = (names seen).flatMap spot.w.index)
    (post := fun t => (∀ x ∈ t.val, Indexed key ni lookups.2 x.1 x.2 (spot.w.index x.1.val)) ∧
      (t.val.flatMap fun x => spot.w.index x.1.val) = (names (ForLoops.left (⟨slots.deref,0⟩ : core.slice.iter.Iter Std.Usize))).flatMap spot.w.index) h
    ⟨by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new,names]⟩ ?_
  rintro seen jt t r cut ⟨good,are⟩ run
  unfold take_libraries_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => x⟩
  | some slot =>
    obtain ⟨o,call,run⟩ := bind_ok.mp run
    have is := library slot o call
    cases o with
    | none =>
      cases same run
      exact ⟨slot,next,good,by rw [are]; simp only [names,List.map_append,List.flatMap_append,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,is]; simp⟩
    | some l =>
      obtain ⟨v,push,run⟩ := bind_ok.mp run
      cases same run
      have push := PartialLoop.pushed _ push
      refine ⟨slot,next,fun x mem => ?_,?_⟩
      · rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact good x mem
        · cases List.mem_singleton.mp mem; exact is
      · rw [push,List.flatMap_append,are]; simp [names]

theorem fold_flat {α β γ : Type} {f : γ → β → γ} (g : α → List β) : ∀ (l : List α) (s : γ), (l.flatMap g).foldl f s = l.foldl (fun s a => (g a).foldl f s) s
  | [], _ => rfl
  | a::l, s => by rw [List.flatMap_cons,List.foldl_append,List.foldl_cons,fold_flat g l]

/-- **`take_libraries`**: the libraries at the front are taken as they would be one after another. -/
theorem take_libraries_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {d : Drain L I N} (supplied : Supplied spot key li ii ni good d) {q r : Queue} {par}
    {single single1 : Std.Usize} {l : L} {b : Bool} (h : take_libraries ii ni q par d.lookups single = ok (b,r,single1)) {s : State} (held : Held spot good q l s) :
    ∃ t, Steps spot.w s t ∧ Held spot good r l t := by
  have still : ∃ t, Steps spot.w s t ∧ Held spot good q l t := ⟨s,.refl s,held⟩
  unfold take_libraries at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h; exact still
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨one,_,h⟩ := bind_ok.mp h
  split at h
  case isFalse => cases same h; exact still
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨two,_,h⟩ := bind_ok.mp h
  split at h
  case isFalse => cases same h; exact still
  obtain ⟨slots,next,h⟩ := bind_ok.mp h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨libraries,ran,h⟩ := bind_ok.mp h
  obtain ⟨⟨b1,q1⟩,read,h⟩ := bind_ok.mp h
  cases b1 with
  | false =>
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h
    obtain ⟨each,_⟩ := libraries_ok supplied.library ran
    have large := read_libraries_ok wide (by rw [deref_val]; exact each) read held.shows
    rw [ite_eq_right Bool.false_ne_true] at large
    subst large; exact still
  | true =>
  obtain ⟨⟨_,vd⟩,drain,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨rest,tasks⟩ := next_libraries_ok next
  obtain ⟨each,all⟩ := libraries_ok supplied.library ran
  have shows := read_libraries_ok wide (by rw [deref_val]; exact each) read held.shows
  rw [ite_eq_left rfl,deref_val,all,fold_flat] at shows
  have queue := held.shows.queue
  rw [tasks] at queue
  obtain ⟨js,front⟩ := stands_libraries queue
  have steps := PeQueue.steps_many spot.w ((names slots.val).map PeQueue.Job.library) front
  have before : ({s with queue := js} : State).behind ((names slots.val).map .library) = s := by
    unfold State.behind; rw [← front]
  have after := PeQueue.fold_comm (State.behind ((names slots.val).map .library)) (PeQueue.behind_step spot.w _) ((names slots.val).map PeQueue.Job.library) {s with queue := js}
  rw [before,List.foldl_map (f := PeQueue.Job.library) (l := names slots.val) (init := s)] at after
  have after : _ = (names slots.val).foldl (fun s a => (spot.w.index a).foldl State.offer s) s := after
  rw [← after] at shows
  have grows : PeQueue.Grows {s with queue := js} (((names slots.val).map PeQueue.Job.library).foldl (State.step spot.w) {s with queue := js}) := by
    rw [List.foldl_map]
    exact PeQueue.grows_fold (fun s a => PeQueue.grows_step spot.w s (.library a) (by simp)) _ _
  generalize ((names slots.val).map PeQueue.Job.library).foldl (State.step spot.w) {s with queue := js} = t at steps shows grows
  have drain : vd = q1.tasks.drop slots.val.length := by
    unfold alloc.collections.vec_deque.VecDeque.drain at drain
    obtain ⟨_,first,drain⟩ := bind_ok.mp drain
    cases same first
    obtain ⟨_,last,drain⟩ := bind_ok.mp drain
    cases same last
    dsimp only at drain
    split at drain
    · cases same drain
      rw [List.take_zero,List.nil_append]; simp
    · simp at drain
  have queue : List.Forall₂ (Stands spot) t.queue vd := by
    have := List.forall₂_drop slots.val.length shows.queue
    rw [show (t.behind ((names slots.val).map .library)).queue = (names slots.val).map .library ++ t.queue from rfl,List.drop_left' (by simp [names])] at this
    rw [drain]; exact this
  exact ⟨t,steps,⟨⟨shows.defined,shows.needed,shows.provider,shows.settled,queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩,
    steps.due held.due,steps.ahead held.ahead,steps.meant supplied.loader.lists held.meant,supplied.loader.later held.good grows.defined grows.needed grows.pulled⟩⟩

/-- **`Drain::take_members`** -/
theorem take_members_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {d d' : Drain L I N} (supplied : Supplied spot key li ii ni good d)
    {q r : Queue} {b : Bool} {back} (h : Drain.take_members li ii ni d q = ok (b,d',back,r)) {s : State} (held : Held spot good q d.load s) :
    Same d d' ∧ ∃ t, Steps spot.w s t ∧ Held spot good r d'.load t := by
  unfold Drain.take_members at h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h
    exact ⟨.refl d,s,.refl s,⟨held.shows.defined,held.shows.needed,held.shows.provider,held.shows.settled,held.shows.queue,held.shows.read,held.shows.sound,held.shows.plain,held.shows.pulled,
      held.shows.order,held.shows.anti,held.shows.noted⟩,held.due,held.ahead,held.meant,held.good⟩
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨⟨b1,q1,l1⟩,run,h⟩ := bind_ok.mp h
    cases same h
    exact ⟨⟨rfl,rfl,rfl⟩,take_run_ok wide supplied.loader supplied.banned supplied.late run held⟩
  · cases same h; exact ⟨.refl d,s,.refl s,held⟩

/-- **`Drain::take_many`**: taking several tasks at once does what taking them one after another does. -/
theorem take_many_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {d d' : Drain L I N} (supplied : Supplied spot key li ii ni good d)
    {q r : Queue} {b : Bool} {back} {single single1 : Std.Usize} (h : Drain.take_many li ii ni d q single = ok (b,d',back,r,single1)) {s : State} (held : Held spot good q d.load s) :
    Same d d' ∧ ∃ t, Steps spot.w s t ∧ Held spot good r d'.load t := by
  unfold Drain.take_many at h
  obtain ⟨⟨b1,d1,back1,q1⟩,members,h⟩ := bind_ok.mp h
  obtain ⟨kept,t,one,held⟩ := take_members_ok wide supplied members held
  cases b1 with
  | true => cases same h; exact ⟨kept,t,one,held⟩
  | false =>
  obtain ⟨⟨b2,q2⟩,objects,h⟩ := bind_ok.mp h
  obtain ⟨u,two,held⟩ := take_objects_ok wide supplied.loader objects held
  cases b2 with
  | true => cases same h; exact ⟨kept,u,one.trans two,held⟩
  | false =>
  obtain ⟨⟨b3,q3,single3⟩,libraries,h⟩ := bind_ok.mp h
  obtain ⟨v,three,held⟩ := take_libraries_ok wide (kept.supplied supplied) libraries held
  cases same h
  exact ⟨kept,v,(one.trans two).trans three,held⟩
#print axioms take_many_ok

end PeQueueRust
