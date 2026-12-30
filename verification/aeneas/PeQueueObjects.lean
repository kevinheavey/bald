import PeQueueMembers

/-! Bald takes the objects of the command line that are queued next to each other together (`take_objects`), in a large link. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Steps)

/-- An object with what of it is new. -/
abbrev Object := bald_pe_extract_steps.Parsed × bald_pe_extract_fresh.Fresh

def toTask (x : Object) : Task := .Object x.1 (some x.2)

/-- **`next_objects`** takes objects from the front. -/
theorem next_objects_ok {tasks rest : List Task} {objects : alloc.vec.Vec Object} (h : next_objects tasks = ok (objects,rest)) : tasks = objects.val.map toTask ++ rest := by
  unfold next_objects next_objects_loop at h
  refine PartialLoop.returns (fun x : List Task × alloc.vec.Vec Object => tasks = x.2.val.map toTask ++ x.1) (fun y : alloc.vec.Vec Object × List Task => tasks = y.1.val.map toTask ++ y.2)
    ?_ (by simp [alloc.vec.Vec.new]) h
  rintro ⟨ts,v⟩ r here run
  dsimp only at here run
  unfold next_objects_loop.body at run
  obtain ⟨o,front,run⟩ := bind_ok.mp run
  cases same front
  cases ts with
  | nil => cases same run; exact here
  | cons task ts =>
  dsimp only [List.head?_cons] at run
  cases task with
  | Imports => cases same run; exact here
  | Library => cases same run; exact here
  | Member => cases same run; exact here
  | Loaded => cases same run; exact here
  | Object p f =>
  cases f with
  | none => cases same run; exact here
  | some f =>
  obtain ⟨b,_,run⟩ := bind_ok.mp run
  split at run
  · obtain ⟨⟨o,ts1⟩,pop,run⟩ := bind_ok.mp run
    cases same pop
    obtain ⟨v1,push,run⟩ := bind_ok.mp run
    cases same run
    dsimp only
    rw [PartialLoop.pushed _ push,here]; simp [toTask]
  · cases same run; exact here

theorem stands_objects {spot : Place} : ∀ {xs : List Object} {ts : List Task} {js : List PeQueue.Job}, List.Forall₂ (Stands spot) js (xs.map toTask ++ ts) →
    ∃ is rest, js = is.map .file ++ rest ∧ List.Forall₂ (Stands spot) rest ts ∧ (∀ i ∈ is, spot.whole i = none) ∧
      List.Forall₂ (fun i x => spot.news i (readsOf x.1 (some x.2)) ∧ ∀ y ∈ x.1.alternates.val, y.1.val.map (·.val) = spot.key y.2.1.val) is xs
  | [], ts, js, h => ⟨[],js,rfl,h,by simp,.nil⟩
  | x::xs, ts, js, h => by
    obtain ⟨j,js',one,more,rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨is,rest,rfl,all,alone,news⟩ := stands_objects more
    cases one with
    | @object i _ _ reads none_ new =>
      exact ⟨i::is,rest,rfl,all,by simpa using ⟨none_,alone⟩,.cons ⟨new _ rfl,reads.spelt⟩ news⟩

variable {L C : Type} {li : Load L C}

/-- **`take_objects`**: the objects at the front are taken as they would be one after another. -/
theorem take_objects_ok (wide : System.Platform.numBits = 64) {spot : Place} {good : State → L → Prop} (loader : Loads spot li good) {q r : Queue} {par} {l : L} {b : Bool}
    (h : take_objects q par = ok (b,r)) {s : State} (held : Held spot good q l s) : ∃ t, Steps spot.w s t ∧ Held spot good r l t := by
  have still : ∃ t, Steps spot.w s t ∧ Held spot good q l t := ⟨s,.refl s,held⟩
  unfold take_objects at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨many,_,h⟩ := bind_ok.mp h
  split at h
  case isFalse => cases same h; exact still
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact still
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact still
  obtain ⟨⟨objects,vd⟩,next,h⟩ := bind_ok.mp h
  have tasks := next_objects_ok next
  obtain ⟨b1,empty,h⟩ := bind_ok.mp h
  have empty : b1 = decide (objects.val = []) := by rw [← same empty]; simp
  split at h
  · rename_i yes
    cases same h
    have none_ : objects.val = [] := of_decide_eq_true (empty.symm.trans yes)
    rw [none_] at tasks
    have : ({q with tasks := vd} : Queue) = q := by rw [← show q.tasks = vd from tasks]
    rw [this]; exact still
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨listed,_,h⟩ := bind_ok.mp h
  obtain ⟨repeats,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨suspects,q1⟩,turns,h⟩ := bind_ok.mp h
  cases same h
  have queue := held.shows.queue
  rw [tasks] at queue
  obtain ⟨is,js,front,queue,alone,news⟩ := stands_objects queue
  -- What each object's turn reads.
  let reads : List Read := objects.val.map fun x => (x.1,some x.2,none)
  have given : Given take_objects.closure.Insts.CoreOpsFunctionFnTupleUsizeTupleShared3ParsedOptionShared4FreshOptionUsize objects (alloc.vec.Vec.len objects).val reads := by
    refine ⟨by simp [reads],fun i lt => ?_⟩
    have lt1 : i.val < objects.val.length := by simpa [reads] using lt
    unfold take_objects.closure.Insts.CoreOpsFunctionFnTupleUsizeTupleShared3ParsedOptionShared4FreshOptionUsize
      take_objects.closure.Insts.CoreOpsFunctionFnTupleUsizeTupleShared3ParsedOptionShared4FreshOptionUsize.call
    dsimp only
    refine bind_ok.mpr ⟨objects.val[i.val],index_run (List.getElem?_eq_getElem lt1),?_⟩
    simp only [reads,List.getElem_map]; rfl
  have which : reads.map Read.reads = objects.val.map fun x => readsOf x.1 (some x.2) := by simp only [reads,List.map_map]; rfl
  have spelt : ∀ x ∈ reads, ∀ y ∈ x.1.alternates.val, y.1.val.map (·.val) = spot.key y.2.1.val := by
    intro x mem
    obtain ⟨o,there,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,within,e⟩ := List.getElem_of_mem there
    rw [← e]
    exact ((List.forall₂_iff_get.mp news).2 n (by rw [news.length_eq]; exact within) within).2
  have start : Shows spot {q with tasks := vd, selection := {q.selection with by_command_line := listed}} {s with queue := js} :=
    ⟨held.shows.defined,held.shows.needed,held.shows.provider,held.shows.settled,queue,held.shows.read,held.shows.sound,held.shows.plain,held.shows.pulled,held.shows.order,
      held.shows.anti,held.shows.noted⟩
  have after := take_turns_ok wide turns given spelt start
  rw [which] at after
  have steps := PeQueue.steps_many spot.w (is.map PeQueue.Job.file) front
  have all := PeQueue.files_many (w := spot.w) (news := spot.news) (is := is) (rs := objects.val.map fun x => readsOf x.1 (some x.2))
    (List.forall₂_map_right_iff.mpr (news.imp fun _ _ x => x.1)) front held.due held.ahead
  rw [all] at steps
  have grows := PeQueue.grows_fold PeQueue.grows_take (objects.val.map fun x => readsOf x.1 (some x.2)) {s with queue := js}
  have loaded : ((objects.val.map fun x => readsOf x.1 (some x.2)).foldl State.take {s with queue := js}).loaded = s.loaded :=
    PeQueue.fold_same State.loaded (fun s r => PeQueue.take_loaded s r) _ _
  generalize (objects.val.map fun x => readsOf x.1 (some x.2)).foldl State.take {s with queue := js} = t at after steps grows loaded
  have pulled : t.pulled = s.pulled := grows.pulled
  refine ⟨_,steps,⟨⟨after.defined,after.needed,after.provider,after.settled,after.queue,after.read,after.sound,after.plain,?_,?_,after.anti,after.noted⟩,
    steps.due held.due,steps.ahead held.ahead,steps.meant loader.lists held.meant,loader.later held.good grows.defined grows.needed rfl⟩⟩
  · show ∀ m, s.pulled (plainly m) = _
    rw [← pulled]; exact after.pulled
  · show _ = (s.loaded ++ is.map PeQueue.Job.file).filterMap spot.member
    rw [after.order,loaded,List.filterMap_append]
    have : (is.map PeQueue.Job.file).filterMap spot.member = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j mem
      obtain ⟨i,there,rfl⟩ := List.mem_map.mp mem
      exact alone i there
    rw [this,List.append_nil]
#print axioms take_objects_ok

end PeQueueRust
