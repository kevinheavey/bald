import PeQueueSupplied

/-! Bald takes the members that are queued next to each other together (`take_run`), if there are many and they were read ahead. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Ahead Due Known News Steps firsts marks asJob)

theorem stands_members {spot : Place} : ∀ {xs : List Wanted} {ts : List Task} {js : List PeQueue.Job}, List.Forall₂ (Stands spot) js (xs.map waiting_ ++ ts) →
    ∃ rest, js = (xs.map plain).map asJob ++ rest ∧ List.Forall₂ (Stands spot) rest ts
  | [], ts, js, h => ⟨js,rfl,h⟩
  | x::xs, ts, js, h => by
    obtain ⟨j,js',one,more,rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨rest,rfl,all⟩ := stands_members more
    cases one
    exact ⟨rest,rfl,all⟩

theorem firsts_same {p q : Member → Bool} (h : ∀ m : Std.Usize × Std.U64, p (plainly m) = q (plainly m)) : ∀ xs : List Wanted, firsts p (xs.map plain) = firsts q (xs.map plain) := by
  intro xs
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,firsts]
    rw [show p (plain x).1 = q (plain x).1 from h x.1,ih h]
    rw [ih (p := PeQueue.mark p (plain x).1) (q := PeQueue.mark q (plain x).1) fun m => by simp only [PeQueue.mark,h m]]

theorem marks_same {p q : Member → Bool} (h : ∀ m : Std.Usize × Std.U64, p (plainly m) = q (plainly m)) (xs : List (Member × Nat)) (m : Std.Usize × Std.U64) :
    marks p xs (plainly m) = marks q xs (plainly m) := by
  rw [Bool.eq_iff_iff,PeQueue.marks_iff,PeQueue.marks_iff,h m]

/-- Only the members taken are noted. -/
theorem Shows.taken {spot : Place} {q : Queue} {s : State} {ts : List Task} {js : List PeQueue.Job} {hs : std.collections.hash.set.HashSet (Std.Usize × Std.U64)} {p : Member → Bool} {n a b}
    (h : Shows spot q s) (queue : List.Forall₂ (Stands spot) js ts) (pulled : ∀ m, p (plainly m) = decide (m ∈ hs.keys)) :
    Shows spot ⟨ts,{q.selection with pulled := hs, fetched := n},a,b⟩ {s with queue := js, pulled := p} :=
  ⟨h.defined,h.needed,h.provider,h.settled,queue,h.read,h.sound,h.plain,pulled,h.order,h.anti,h.noted⟩

/-- **`take_loaded`** -/
theorem take_loaded_ok (wide : System.Platform.numBits = 64) {spot : Place} {q r : Queue} {par} {run : Run} {loaded : Slice Loaded} {late} (late_ : late.entries = [])
    (h : take_loaded q par run loaded late = ok r) {s : State} {xs : List Wanted} {ts : List Task} {js : List PeQueue.Job} {hs : std.collections.hash.set.HashSet (Std.Usize × Std.U64)}
    {before : Queue} (is : q = {before with selection := {before.selection with pulled := hs}, single := q.single, patience := q.patience})
    (tasks : q.tasks = xs.map waiting_ ++ ts) (count : run.tasks.val = xs.length) (queue : List.Forall₂ (Stands spot) js ts)
    (shows : Shows spot before s) (pulled : ∀ m, marks s.pulled (run.members.val.map plain) (plainly m) = decide (m ∈ hs.keys))
    (right : List.Forall₂ (fun (x : Wanted) y => Right spot s (plainly x.1) y) run.members.val loaded.val) :
    Shows spot r (((loaded.val.map fun y => readsOf y.parsed y.fresh).foldl State.take {s with queue := js}).having (marks s.pulled (run.members.val.map plain))
      (s.loaded ++ (run.members.val.map plain).map asJob)) := by
  unfold take_loaded at h
  obtain ⟨⟨_,vd⟩,drain,h⟩ := bind_ok.mp h
  have drain : vd = ts := by
    unfold alloc.collections.vec_deque.VecDeque.drain at drain
    obtain ⟨_,first,drain⟩ := bind_ok.mp drain
    cases same first
    obtain ⟨_,last,drain⟩ := bind_ok.mp drain
    cases same last
    dsimp only at drain
    split at drain
    · cases same drain
      rw [tasks,count,List.take_zero,List.nil_append]
      exact List.drop_left' (List.length_map ..)
    · simp at drain
  subst drain
  obtain ⟨n,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨suspects,q1⟩,turns,h⟩ := bind_ok.mp h
  have size := right.length_eq
  -- What each member's turn reads.
  let reads : List Read := List.zipWith (fun (x : Wanted) (y : Loaded) => (y.parsed,y.fresh,some x.2)) run.members.val loaded.val
  have given : Given take_loaded.closure.Insts.CoreOpsFunctionFnTupleUsizeTupleShared6ParsedOptionShared7FreshOptionUsize (loaded,run) (Slice.len loaded).val reads := by
    refine ⟨by simp [reads,size],fun i lt => ?_⟩
    have lt1 : i.val < loaded.val.length := by simp [reads] at lt; omega
    have lt2 : i.val < run.members.val.length := by omega
    unfold take_loaded.closure.Insts.CoreOpsFunctionFnTupleUsizeTupleShared6ParsedOptionShared7FreshOptionUsize
      take_loaded.closure.Insts.CoreOpsFunctionFnTupleUsizeTupleShared6ParsedOptionShared7FreshOptionUsize.call
    dsimp only
    refine bind_ok.mpr ⟨loaded.val[i.val],?_,bind_ok.mpr ⟨loaded.val[i.val].parsed,rfl,bind_ok.mpr ⟨loaded.val[i.val].fresh,?_,bind_ok.mpr ⟨run.members.val[i.val],?_,?_⟩⟩⟩⟩
    · unfold Slice.index_usize; rw [Slice.getElem?_Usize_eq,List.getElem?_eq_getElem lt1]
    · cases loaded.val[i.val].fresh <;> rfl
    · exact index_run (List.getElem?_eq_getElem lt2)
    · simp only [reads,List.getElem_zipWith]; rfl
  have which : reads.map Read.reads = loaded.val.map fun y => readsOf y.parsed y.fresh := by
    have : ∀ (a : List Wanted) (b : List Loaded), a.length = b.length → (List.zipWith (fun (x : Wanted) (y : Loaded) => ((y.parsed,y.fresh,some x.2) : Read)) a b).map Read.reads =
        b.map fun y => readsOf y.parsed y.fresh := by
      intro a
      induction a with
      | nil => intro b e; cases b with
        | nil => rfl
        | cons => simp at e
      | cons x a ih => intro b e; cases b with
        | nil => simp at e
        | cons y b => simp only [List.zipWith_cons_cons,List.map_cons,ih b (by simpa using e)]; rfl
    exact this _ _ size
  have spelt : ∀ x ∈ reads, ∀ y ∈ x.1.alternates.val, y.1.val.map (·.val) = spot.key y.2.1.val := by
    intro x mem y there
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem mem
    have lt1 : i < loaded.val.length := by simp [reads] at lt; omega
    have := (List.forall₂_iff_get.mp right).2 i (by omega) lt1
    refine this.spelt y ?_
    rw [← e] at there
    simpa [reads] using there
  have start : Shows spot {q with tasks := vd, selection := {q.selection with fetched := n}} {s with queue := js, pulled := marks s.pulled (run.members.val.map plain)} := by
    rw [is]; exact shows.taken queue pulled
  have after := take_turns_ok wide turns given spelt start
  rw [which] at after
  generalize loaded.val.map (fun y => readsOf y.parsed y.fresh) = rs at after ⊢
  have same_ : ∀ p l, (rs.foldl State.take ({s with queue := js} : State)).having p l = rs.foldl State.take (({s with queue := js} : State).having p l) := fun p l =>
    PeQueue.fold_comm (State.having p l) (PeQueue.having_take p l) rs _
  have order : (rs.foldl State.take ({s with queue := js, pulled := marks s.pulled (run.members.val.map plain)} : State)).loaded = s.loaded := by
    clear after which
    exact PeQueue.fold_same State.loaded (fun s r => PeQueue.take_loaded s r) rs _
  generalize eq : rs.foldl State.take ({s with queue := js, pulled := marks s.pulled (run.members.val.map plain)} : State) = t at after order
  have goal_ : (rs.foldl State.take ({s with queue := js} : State)).having (marks s.pulled (run.members.val.map plain)) (s.loaded ++ (run.members.val.map plain).map asJob) =
      {t with loaded := t.loaded ++ (run.members.val.map plain).map asJob} := by
    rw [order,← eq,same_]
    exact (PeQueue.fold_comm (fun u : State => {u with loaded := s.loaded ++ (run.members.val.map plain).map asJob})
      (fun u r => PeQueue.take_comm (fun u : State => {u with loaded := s.loaded ++ (run.members.val.map plain).map asJob}) (fun _ _ => rfl)
        (fun s x => by unfold State.refer State.fetch; dsimp only; split; rfl; split; rfl; split <;> rfl)
        (fun s x => by unfold State.ask; dsimp only; split <;> rfl) (fun _ _ => rfl) (fun s x => by unfold State.declare; dsimp only; split <;> rfl) u r) rs
      ({s with queue := js, pulled := marks s.pulled (run.members.val.map plain)} : State)).symm
  rw [goal_]
  clear goal_ eq
  obtain ⟨it,start_,h⟩ := bind_ok.mp h
  cases same start_
  obtain ⟨sel1,noted,h⟩ := bind_ok.mp h
  obtain ⟨it1,start_,h⟩ := bind_ok.mp h
  cases same start_
  obtain ⟨sel2,ordered,h⟩ := bind_ok.mp h
  cases same h
  have suspect : ∃ l, sel1 = {q1.selection with suspects := l} := by
    unfold take_loaded_loop0 at noted
    refine PartialLoop.returns (fun x => ∃ l, x.2 = {q1.selection with suspects := l}) (fun y => ∃ l, y = {q1.selection with suspects := l}) ?_ ⟨_,rfl⟩ noted
    rintro ⟨jt,u⟩ r ⟨l,e⟩ run_
    dsimp only at e
    subst e
    unfold take_loaded_loop0.body at run_
    obtain ⟨⟨o,jt'⟩,_,run_⟩ := bind_ok.mp run_
    cases o with
    | none => cases same run_; exact ⟨l,rfl⟩
    | some a =>
      obtain ⟨_,_,run_⟩ := bind_ok.mp run_
      obtain ⟨v,_,run_⟩ := bind_ok.mp run_
      cases same run_
      exact ⟨v,rfl⟩
  obtain ⟨l,rfl⟩ := suspect
  have pushed : ∃ v : alloc.vec.Vec (Std.Usize × Std.U64), sel2 = {q1.selection with suspects := l, order := v} ∧ v.val = q1.selection.order.val ++ run.members.val.map (·.1) := by
    unfold take_loaded_loop1 at ordered
    have whole : ForLoops.left (⟨run.members.deref,0⟩ : core.slice.iter.Iter Wanted) = run.members.val := by rw [← deref_val run.members]; simp [ForLoops.left]
    rw [← whole]
    refine ForLoops.over (rem := ForLoops.left) (inv := fun seen (t : Selection) => ∃ v : alloc.vec.Vec (Std.Usize × Std.U64), t = {q1.selection with suspects := l, order := v} ∧
        v.val = q1.selection.order.val ++ seen.map (·.1))
      (post := fun t => ∃ v : alloc.vec.Vec (Std.Usize × Std.U64), t = {q1.selection with suspects := l, order := v} ∧
        v.val = q1.selection.order.val ++ (ForLoops.left (⟨run.members.deref,0⟩ : core.slice.iter.Iter Wanted)).map (·.1)) ordered ⟨_,rfl,by simp⟩ ?_
    rintro seen jt t r cut ⟨v,rfl,here⟩ run_
    unfold take_loaded_loop1.body at run_
    obtain ⟨⟨o,it'⟩,next,run_⟩ := bind_ok.mp run_
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none => cases same run_; exact ⟨next,fun x => x⟩
    | some x =>
      obtain ⟨v1,push,run_⟩ := bind_ok.mp run_
      obtain ⟨o,get,run_⟩ := bind_ok.mp run_
      have : o = none := by
        unfold std.collections.hash.map.HashMap.get at get
        rw [late_] at get
        exact (same get).symm
      subst this
      cases same run_
      exact ⟨x,next,v1,rfl,by rw [PartialLoop.pushed _ push,here]; simp⟩
  obtain ⟨v,rfl,pushed⟩ := pushed
  refine ⟨after.defined,after.needed,after.provider,after.settled,after.queue,after.read,after.sound,after.plain,after.pulled,?_,after.anti,after.noted⟩
  show v.val.map plainly = (t.loaded ++ (run.members.val.map plain).map asJob).filterMap spot.member
  rw [pushed,List.map_append,List.filterMap_append,after.order]
  congr 1
  rw [List.map_map,List.filterMap_map,List.filterMap_map]
  exact (congrFun (List.filterMap_eq_map (f := fun x : Wanted => plainly x.1)) _).symm

variable {L C : Type} {li : Load L C}

/-- **`take_run`**: the members at the front are taken as they would be one after another. -/
theorem take_run_ok (wide : System.Platform.numBits = 64) {spot : Place} {good : State → L → Prop} (loader : Loads spot li good) {q r : Queue} {par} {l l' : L} {banned late} {stop b : Bool}
    (none_ : banned.keys = []) (late_ : late.entries = []) (h : take_run li q par l (banned,late) stop = ok (b,r,l')) {s : State} (held : Held spot good q l s) :
    ∃ t, Steps spot.w s t ∧ Held spot good r l' t := by
  have still : ∃ t, Steps spot.w s t ∧ Held spot good q l t := ⟨s,.refl s,held⟩
  unfold take_run at h
  dsimp only at h
  obtain ⟨n,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact still
  obtain ⟨c,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact still
  obtain ⟨⟨run,hs⟩,of_,h⟩ := bind_ok.mp h
  obtain ⟨xs,rest,tasks,count,found⟩ := of_ok wide none_ of_
  obtain ⟨apart,new⟩ := PeQueue.firsts_new (xs.map plain) (among q.selection.pulled.keys)
  rw [← found.first] at apart new
  have pulled : ∀ m, s.pulled (plainly m) = among q.selection.pulled.keys (plainly m) := fun m => by rw [among_is]; exact held.shows.pulled m
  -- What the loader gives.
  obtain ⟨⟨l1,loaded⟩,load,h⟩ := bind_ok.mp h
  have load : (loaded.val = [] ∧ l1 = l) ∨ (good {s with pulled := marks s.pulled ((run.members.val.take loaded.val.length).map plain)} l1 ∧
      List.Forall₂ (fun (x : Wanted) y => Right spot s (plainly x.1) y) (run.members.val.take loaded.val.length) loaded.val) := by
    split at load
    · cases same load; exact .inl ⟨rfl,rfl⟩
    · obtain ⟨⟨loaded1,l2⟩,run_,load⟩ := bind_ok.mp load
      cases same load
      have := loader.many held.good (by
          rw [deref_val]; refine List.Nodup.of_map plainly ?_
          rw [List.map_map] at apart ⊢; exact apart)
        (fun x mem => by
          rw [deref_val] at mem
          rw [pulled]; exact new (plain x) (List.mem_map_of_mem mem))
        (fun x mem => by
          rw [deref_val] at mem
          obtain ⟨js,front,_⟩ := stands_members (tasks ▸ held.shows.queue)
          have there := PeQueue.firsts_mem _ (found.first ▸ List.mem_map_of_mem (f := plain) mem)
          exact held.meant.queued _ _ (front ▸ List.mem_append_left _ (List.mem_map_of_mem (f := asJob) there))) run_
      rw [deref_val] at this
      exact .inr this
  obtain ⟨⟨single,patience⟩,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨run1,hs1⟩,cut_,h⟩ := bind_ok.mp h
  obtain ⟨le,members,within,firsts_,now⟩ := cut_ok cut_ count found
  rw [show (alloc.vec.Vec.len loaded).val = loaded.val.length by simp] at le members firsts_ now
  have marked : ∀ m, marks s.pulled ((run.members.val.take loaded.val.length).map plain) (plainly m) = decide (m ∈ hs1.keys) := fun m => by
    rw [marks_same pulled,marks_among now,among_is]
  obtain ⟨b1,empty,h⟩ := bind_ok.mp h
  have empty : b1 = decide (loaded.val = []) := by rw [← same empty]; simp
  split at h
  · -- Nothing is taken.
    rename_i yes
    cases same h
    have none_ : loaded.val = [] := of_decide_eq_true (empty.symm.trans yes)
    rw [none_] at marked load
    simp only [List.length_nil,List.take_zero,List.map_nil,PeQueue.marks,List.foldl_nil] at marked load
    refine ⟨s,.refl s,⟨held.shows.taken (p := s.pulled) held.shows.queue marked,held.due,held.ahead,held.meant,?_⟩⟩
    rcases load with ⟨_,rfl⟩ | ⟨g,_⟩
    · exact held.good
    · exact g
  · rename_i no
    have some_ : loaded.val ≠ [] := fun e => no (by rw [empty,e]; rfl)
    obtain ⟨g,right⟩ := load.resolve_left fun x => some_ x.1
    obtain ⟨q1,taken,h⟩ := bind_ok.mp h
    cases same h
    -- The jobs of the members that are taken.
    have queue := held.shows.queue
    rw [tasks,← List.take_append_drop run1.tasks.val xs,List.map_append,List.append_assoc] at queue
    obtain ⟨js,front,queue⟩ := stands_members queue
    have first : firsts s.pulled ((xs.take run1.tasks.val).map plain) = (run.members.val.take loaded.val.length).map plain := by rw [firsts_same pulled]; exact firsts_
    have shows := take_loaded_ok wide late_ taken (before := q) (s := s) (xs := xs.take run1.tasks.val) (js := js) (hs := hs1) rfl
      (by rw [← List.append_assoc,← List.map_append,List.take_append_drop]; exact tasks) (by rw [List.length_take]; omega) queue held.shows
      (by rw [members]; exact marked) (by rw [members,deref_val]; exact right)
    rw [members,deref_val] at shows
    have steps := PeQueue.steps_many spot.w (((xs.take run1.tasks.val).map plain).map PeQueue.asJob) front
    have many := PeQueue.members_many (w := spot.w) (s0 := s) ((xs.take run1.tasks.val).map plain) (rs := loaded.val.map fun y => readsOf y.parsed y.fresh) (s := {s with queue := js})
      (by
        rw [show State.pulled {s with queue := js} = s.pulled from rfl,first,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
        exact right.imp fun _ _ x => x.news) (held.due.other rfl rfl rfl rfl) (fun _ x => x) fun _ x => x
    dsimp only at many
    rw [many,first] at steps
    refine ⟨_,steps,⟨shows,steps.due held.due,steps.ahead held.ahead,steps.meant loader.lists held.meant,?_⟩⟩
    have grows := PeQueue.grows_fold PeQueue.grows_take (loaded.val.map fun y => readsOf y.parsed y.fresh) {s with queue := js}
    exact loader.later g grows.defined grows.needed rfl
#print axioms take_run_ok

end PeQueueRust
