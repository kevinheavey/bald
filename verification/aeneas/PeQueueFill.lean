import PeQueueChains

/-! Bald queues what the command line names, in its order (`fill`). -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Job)
set_option linter.unusedSectionVars false

/-- What an entry of the command line stands for. -/
inductive Enters (spot : Place) : Job → bald_pe_extract_steps.Step → Prop
  | object {i p} (reads : Record spot.key p (spot.w.file i)) (alone : spot.whole i = none) : Enters spot (.file i) (.Object p)
  | imports {i p} (reads : Record spot.key p (spot.w.file i)) (alone : spot.whole i = none) : Enters spot (.file i) (.Imports p)
  | loaded {i m p} (reads : Record spot.key p (spot.w.file i)) (whole : spot.whole i = some (plainly m)) : Enters spot (.file i) (.Loaded m p)
  | library (l : Std.Usize) : Enters spot (.library l.val) (.Library l)

/-- An entry of the command line comes into the queue. A library counts as read from then on, and a member that is loaded anyway as taken. -/
def enter (whole : Nat → Option Member) (s : State) : Job → State
  | .library l => {s with read := PeQueue.mark s.read l, queue := s.queue ++ [.library l]}
  | .file i => {s with pulled := (whole i).elim s.pulled (PeQueue.mark s.pulled), queue := s.queue ++ [.file i]}
  | j => {s with queue := s.queue ++ [j]}

/-- What was worked out ahead for each object, in their order: `fresh` may end early. -/
def Worked (spot : Place) : List Job → List bald_pe_extract_steps.Step → List bald_pe_extract_fresh.Fresh → Prop
  | .file i :: js, .Object p :: ss, f :: fs => spot.news i (readsOf p (some f)) ∧ Worked spot js ss fs
  | _ :: js, _ :: ss, fs => Worked spot js ss fs
  | _, _, _ => True

/-- **`fill`** -/
theorem fill_ok {spot : Place} {q r : Queue} {s : State} {jobs : List Job} {steps : alloc.vec.Vec bald_pe_extract_steps.Step} {fresh}
    (h : fill q steps fresh = ok r) (shows : Shows spot q s) (enters : List.Forall₂ (Enters spot) jobs steps.val)
    (worked : Worked spot jobs steps.val fresh.val) :
    Shows spot r (jobs.foldl (enter spot.whole) s) := by
  unfold fill at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨⟨vd,sel⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold fill_loop at ran
  refine PartialLoop.returns_any
    (fun x : alloc.vec.into_iter.IntoIter bald_pe_extract_steps.Step × List Task × Selection ×
        alloc.vec.into_iter.IntoIter bald_pe_extract_fresh.Fresh =>
      ∃ seen rest, jobs = seen ++ rest ∧ List.Forall₂ (Enters spot) rest x.1.val ∧ Worked spot rest x.1.val x.2.2.2.val ∧
        Shows spot {q with tasks := x.2.1, selection := x.2.2.1} (seen.foldl (enter spot.whole) s))
    (fun x : List Task × Selection => Shows spot {q with tasks := x.1, selection := x.2} (jobs.foldl (enter spot.whole) s))
    ?_ ⟨[],jobs,rfl,enters,worked,shows⟩ ran
  rintro ⟨i,vd,sel,fr⟩ out ⟨seen,rest,rfl,enters,worked,shows⟩ one
  dsimp only at one enters worked shows
  unfold fill_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  unfold alloc.vec.into_iter.IteratorIntoIter.next at next
  split at next
  · rename_i none_
    cases same next
    cases same one
    rw [none_] at enters
    cases enters
    rwa [List.append_nil]
  · rename_i step more some_
    cases same next
    rw [some_] at enters worked
    cases enters with
    | @cons j _ js _ enters rest_ =>
    obtain ⟨⟨sel1,fr1,t⟩,task,one⟩ := bind_ok.mp one
    obtain ⟨vd1,push,one⟩ := bind_ok.mp one
    cases same push
    cases same one
    refine ⟨seen ++ [j],js,by simp,by simpa using rest_,?_,?_⟩
    · cases enters with
      | object reads alone =>
        obtain ⟨⟨o,fr2⟩,next,task⟩ := bind_ok.mp task
        cases same task
        cases l : fr.val with
        | nil =>
          unfold alloc.vec.into_iter.IteratorIntoIter.next at next
          rw [l] at worked
          split at next
          · cases same next; simpa [Worked,l] using worked
          · rename_i a b e; rw [l] at e; cases e
        | cons f fs =>
          rw [l] at worked
          unfold alloc.vec.into_iter.IteratorIntoIter.next at next
          split at next
          · rename_i e; rw [l] at e; cases e
          · rename_i a b e; rw [l] at e; cases e; cases same next; simpa using worked.2
      | imports => cases same task; simp only [Worked] at worked; simpa using worked
      | loaded => obtain ⟨⟨_,_⟩,_,task⟩ := bind_ok.mp task; cases same task; simp only [Worked] at worked; simpa using worked
      | library => obtain ⟨⟨_,_⟩,_,task⟩ := bind_ok.mp task; cases same task; simp only [Worked] at worked; simpa using worked
    dsimp only
    rw [List.foldl_append]
    generalize seen.foldl (enter spot.whole) s = t0 at shows ⊢
    have queue : ∀ {t}, Stands spot j t → List.Forall₂ (Stands spot) (t0.queue ++ [j]) (vd ++ [t]) := fun st => List.rel_append shows.queue (.cons st .nil)
    cases enters with
    | object reads alone =>
      obtain ⟨⟨o,fr2⟩,next,task⟩ := bind_ok.mp task
      cases same task
      have new : ∀ f, o = some f → spot.news _ (readsOf _ (some f)) := fun f is => by
        subst is
        unfold alloc.vec.into_iter.IteratorIntoIter.next at next
        split at next
        · cases same next
        · rename_i a b e; rw [e] at worked; cases same next; exact worked.1
      simp only [List.foldl_cons,List.foldl_nil,enter,alone,Option.elim_none]
      exact ⟨shows.defined,shows.needed,shows.provider,shows.settled,queue (.object reads alone new),shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    | imports reads alone =>
      cases same task
      simp only [List.foldl_cons,List.foldl_nil,enter,alone,Option.elim_none]
      exact ⟨shows.defined,shows.needed,shows.provider,shows.settled,queue (.imports reads alone),shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    | @loaded i m p reads whole =>
      obtain ⟨⟨b,hs⟩,ins,task⟩ := bind_ok.mp task
      cases same task
      simp only [List.foldl_cons,List.foldl_nil,enter,whole,Option.elim_some]
      refine ⟨shows.defined,shows.needed,shows.provider,shows.settled,queue (.loaded reads whole),shows.read,shows.sound,shows.plain,fun n => ?_,shows.order,shows.anti,shows.noted⟩
      have pulled := shows.pulled n
      dsimp only at pulled ⊢
      rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => member_eq y m] at ins
      have marked : PeQueue.mark t0.pulled (plainly m) (plainly n) = (decide (n = m) || decide (n ∈ sel.pulled.keys)) := by
        rw [← pulled]
        unfold PeQueue.mark
        congr 1
        exact decide_eq_decide.mpr ⟨plainly_inj,fun e => by rw [e]⟩
      rw [marked]
      split at ins
      · rename_i old
        cases same ins
        by_cases e : n = m
        · simp [e,old]
        · simp [e]
      · cases same ins
        simp
    | library l =>
      obtain ⟨⟨b,hs⟩,ins,task⟩ := bind_ok.mp task
      cases same task
      simp only [List.foldl_cons,List.foldl_nil,enter]
      refine ⟨shows.defined,shows.needed,shows.provider,shows.settled,queue (.library l),fun k => ?_,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
      have := shows.read k
      dsimp only at this ⊢
      rw [(insert_ok ins).2 k,← this,← Bool.or_assoc]
      unfold PeQueue.mark
      congr 2
      simp [UScalar.eq_equiv]
#print axioms fill_ok

end PeQueueRust
