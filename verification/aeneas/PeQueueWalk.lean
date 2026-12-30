import PeQueueAhead

/-! Bald's whole walk over the inputs (`walk_with_optional`): the files, the default libraries, the late roots, and the rounds over the fallbacks. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Asked Job)
set_option linter.unusedSectionVars false

/-- What the walk is given besides the files: the libraries that they ask for by default, and the late roots, some of which are optional. -/
structure Rest where
  deferred : List Nat
  late : List Nat
  optional : List Nat

/-- **The walk of the model**, with its four parts. -/
inductive Walks (w : PeQueue.World) (key : Nat → List Nat) (x : Rest) (s r : State) : Prop
  | intro {t u v : State} (files : State.Drains w s t) (libraries : State.Drains w (x.deferred.foldl State.ask t) u)
      (rounds : Settles w key x.optional (x.late.foldl State.refer u) v) (chains : Follow w key x.optional v r)

section
variable {L I N C : Type} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
  {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)}

/-- **`Drain::first_stage`** -/
theorem first_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {x : Rest} {deferred : Slice Std.Usize}
    (is : x.deferred = names deferred.val) {d d' : Drain L I N} {q r : Queue} {s : State} {back u}
    (supplied : Supplied spot key li ii ni good d)
    (h : Drain.first_stage li ii ni d q deferred = ok (.Ok u,d',back,r)) (held : Held spot good q d.load s) :
    Same d d' ∧ ∃ t u, State.Drains spot.w s t ∧ State.Drains spot.w (x.deferred.foldl State.ask t) u ∧ Held spot good r d'.load u := by
  unfold Drain.first_stage at h
  obtain ⟨⟨r1,d1,b1,q1⟩,run,h⟩ := bind_ok.mp h
  cases r1 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  obtain ⟨q2,ask,h⟩ := bind_ok.mp h
  obtain ⟨⟨r2,d2,b2,q3⟩,run2,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨kept,t,files,held⟩ := run_ok wide supplied run held
  have shows := queue_libraries_ok ask held.shows
  rw [← is] at shows
  obtain ⟨kept2,u,libraries,held⟩ := run_ok wide (kept.supplied supplied) run2
    (held.next supplied.loader shows (PeQueue.Due.fold PeQueue.Due.ask _ held.due) (PeQueue.Meant.fold PeQueue.Meant.ask _ held.meant) (PeQueue.grows_fold PeQueue.grows_ask _ _))
  exact ⟨kept.trans kept2,t,u,files,libraries,held⟩

/-- **`Drain::later_rounds`**, where no round was begun before. -/
theorem later_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {W : Member → Prop} (true_ : spot.w.True W) {x : Rest} {late optional : Slice Std.Usize} (is : x.late = names late.val)
    (opt : x.optional = names optional.val) {d d' : Drain L I N} {q r : Queue} {u : State} {back n}
    (supplied : Supplied spot key li ii ni good d)
    (h : Drain.later_rounds li ii ni d q late (true,optional) none = ok (.Ok n,d',back,r)) (held : Held spot good q d.load u)
    (asked : Asked spot.w W (fun _ => False) u) (aliased : ∀ id, u.aliased id = false) :
    ∃ v z, Settles spot.w spot.key x.optional (x.late.foldl State.refer u) v ∧ Follow spot.w spot.key x.optional v z ∧ Held spot good r d'.load z := by
  obtain ⟨xd,xl,xo⟩ := x
  dsimp only at is opt ⊢
  subst opt
  unfold Drain.later_rounds at h
  dsimp only at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨c,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨⟨r1,q1⟩,refs,h⟩ := bind_ok.mp h
  cases r1 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  have shows := references_ok wide gives_copied refs held.shows
  rw [show left _ = xl by rw [is]; simp [left]] at shows
  have held := held.next supplied.loader shows (PeQueue.Due.fold PeQueue.Due.refer _ held.due) (PeQueue.Meant.fold PeQueue.Meant.refer _ held.meant) (PeQueue.grows_fold PeQueue.grows_refer _ _)
  obtain ⟨hs,empty,h⟩ := bind_ok.mp h
  have empty : hs.keys = [] := by rw [← same empty]
  have asked := PeQueue.fold_asked (f := State.refer) (fun h a => h.refer a) xl asked
  have aliased : ∀ id : Std.Usize, (xl.foldl State.refer u).aliased id.val = decide (id ∈ hs.keys) := fun id => by
    rw [(PeQueue.refers_same _ _).2.1,aliased,empty]; simp
  obtain ⟨⟨r2,d1,b1,q2,hs1⟩,rounds,h⟩ := bind_ok.mp h
  cases r2 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  obtain ⟨kept,v,settles,held,_,aliased⟩ := rounds_ok wide true_ supplied rounds held asked aliased
  dsimp only [ite_true] at h
  obtain ⟨⟨r3,d2,b2,q3,hs2⟩,chains,h⟩ := bind_ok.mp h
  cases r3 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  cases same h
  obtain ⟨_,z,follow,held,_⟩ := follow_ok wide (kept.supplied supplied) chains held aliased
  exact ⟨v,z,settles,follow,held⟩

/-- The state before anything is read: some names have a definition already. -/
def opening (defined : List Nat) : State := {defined := fun id => decide (id ∈ defined)}

theorem zeros_ok {n : Std.Usize} {st : bald_archive_extract.IdState} (h : bald_archive_extract.IdState.new n = ok (.Ok st)) (a : Nat) : bits st.bits.val a = 0 := by
  unfold bald_archive_extract.IdState.new at h
  obtain ⟨⟨r,v⟩,room,h⟩ := bind_ok.mp h
  cases same room
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  obtain ⟨v1,resize,h⟩ := bind_ok.mp h
  cases same h
  have is : v1.val = List.replicate n.val 0#u8 := by
    unfold alloc.vec.Vec.resize at resize
    split at resize
    · rename_i less; simp at less
    · obtain ⟨_,c,resize⟩ := bind_ok.mp resize
      cases same c; cases same resize
      simp [List.resize]
  unfold bits
  rw [is,List.getElem?_replicate]
  split <;> rfl

theorem nobody_ok {par : bald_par.Par} {n : Std.Usize} {p : bald_pe_extract_level.providers.Providers} (h : bald_pe_extract_level.providers.Providers.new par n = ok p) (a : Nat) :
    word p a = 2^63-1 := by
  unfold bald_pe_extract_level.providers.Providers.new at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨w,_,h⟩ := bind_ok.mp h
  dsimp only at h
  rw [none_val,Std.bind_ok] at h
  obtain ⟨v,grow,h⟩ := bind_ok.mp h
  cases same h
  have is : v.val = List.replicate n.val 0x7fffffffffffffff#u64 := by
    have room : (alloc.vec.Vec.with_capacity Std.U64 w).val = [] := by simp [alloc.vec.Vec.with_capacity]
    unfold bald_parallel_write.grow_to at grow
    rw [room] at grow
    split at grow
    · rename_i less
      have : n.val = 0 := by simpa using less
      rw [← same grow,room,this]; rfl
    · unfold alloc.vec.Vec.resize at grow
      split at grow
      · rename_i less; simp [alloc.vec.Vec.with_capacity] at less
      · obtain ⟨y,c,grow⟩ := bind_ok.mp grow
        obtain rfl : _ = y := same c
        rw [← same grow]
        simp only [alloc.vec.Vec.from_val,room]
        simp [List.resize]
  unfold word
  dsimp only
  rw [is,List.getElem?_replicate]
  split <;> rfl

theorem enter_aliased (whole : Nat → Option Member) (jobs : List Job) (s : State) : (jobs.foldl (enter whole) s).aliased = s.aliased :=
  PeQueue.fold_same State.aliased (fun s j => by unfold enter; split <;> rfl) jobs s

/-- No member waits in the queue at first, and only members that are loaded anyway count as taken. -/
theorem enter_asked {spot : Place} {W : Member → Prop} (given : ∀ i m, spot.whole i = some m → W m) {jobs : List Job} {steps : List bald_pe_extract_steps.Step}
    (enters : List.Forall₂ (Enters spot) jobs steps) : ∀ {s : State}, Asked spot.w W (fun _ => False) s → Asked spot.w W (fun _ => False) (jobs.foldl (enter spot.whole) s) := by
  induction enters with
  | nil => exact id
  | @cons j _ js _ one _ ih =>
    intro s h
    refine ih ?_
    have file : ∀ i, Asked spot.w W (fun _ => False) (enter spot.whole s (.file i)) := fun i => by
      refine ⟨fun id on no => ?_,fun m id mem => ?_,h.known,fun m p a b id mem => ?_,h.due⟩
      · obtain ⟨m,is,e⟩ := h.fetched id on no
        refine ⟨m,is,e.imp (fun p => ?_) (fun q => List.mem_append_left _ q)⟩
        dsimp only [enter]
        cases spot.whole i with
        | none => exact p
        | some n => exact PeQueue.mark_iff.mpr (.inr p)
      · dsimp only [enter] at mem
        exact h.reasons m id (by simpa using mem)
      · dsimp only [enter] at p
        cases w : spot.whole i with
        | none => rw [w] at p; exact h.read m p a b id mem
        | some n =>
          rw [w] at p
          rcases PeQueue.mark_iff.mp p with e | p
          · exact absurd (e ▸ given i n w) a
          · exact h.read m p a b id mem
    cases one with
    | object => exact file _
    | imports => exact file _
    | loaded => exact file _
    | library l => exact h.other rfl rfl rfl rfl rfl rfl fun _ _ => by simp [enter]

theorem asks_asked {w : PeQueue.World} {W : Member → Prop} (l : List Nat) {s : State} (h : Asked w W (fun _ => False) s) :
    Asked w W (fun _ => False) (l.foldl State.ask s) := PeQueue.fold_asked (f := State.ask) (fun h a => h.ask a) l h

theorem otherwise {α : Type} {c : Prop} [Decidable c] {a b r : α} (no : ¬c) (h : (if c then a else b) = r) : b = r := by rwa [ite_eq_right no] at h

theorem gives_vec : Gives (core.iter.traits.collect.IntoIteratorVec Std.Usize).iteratorInst.next (fun v => names v.val) := by
  intro v o v' h
  replace h : alloc.vec.into_iter.IteratorIntoIter.next v = ok (o,v') := h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i none_
    cases same h
    simp [names,none_]
  · rename_i x rest some_
    cases same h
    simp [names,some_]

/-- **`walk_with_optional`, where nothing is resumed.** Bald loads the members that the model's walk loads, in the same order. -/
theorem walk_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop} {W : Member → Prop} (true_ : spot.w.True W)
    (given : ∀ i m, spot.whole i = some m → W m) {par : bald_par.Par} {walk : Walk} {optional : Slice Std.Usize} {p : I × N} {load : L}
    {jobs : List Job} (enters : List.Forall₂ (Enters spot) jobs walk.command_line.val) (fallbacks : walk.fallbacks = true) {out : Outcome} {point rest}
    (once : Once jobs) (news : spot.news = newsOf spot.w jobs)
    (supplied : ∀ d : Drain L I N, d.lookups = p → d.banned = walk.banned → d.late_exports = walk.late_exports → Supplied spot key li ii ni good d)
    (begins : good (jobs.foldl (enter spot.whole) (opening (names walk.defined.val))) load)
    (h : walk_with_optional ii ni li par walk optional p load none none = ok (.Ok (out,point),rest)) :
    ∃ r, Walks spot.w spot.key ⟨names walk.deferred_libraries.val,names walk.stage_two.val,names optional.val⟩
        (jobs.foldl (enter spot.whole) (opening (names walk.defined.val))) r ∧ out.order.val.map plainly = r.loaded.filterMap spot.member := by
  unfold walk_with_optional at h
  dsimp only at h
  obtain ⟨inputs,_,h⟩ := bind_ok.mp h
  obtain ⟨resume,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨vd,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨r1,zeros,h⟩ := bind_ok.mp h
  cases r1 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok st =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  dsimp only at h
  obtain ⟨lazy,nobody,h⟩ := bind_ok.mp h
  obtain ⟨hs,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨hs1,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨bools,_,h⟩ := bind_ok.mp h
  obtain ⟨hm,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨_,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨_,none_,h⟩ := bind_ok.mp h
  cases same none_
  obtain ⟨_,none_,h⟩ := bind_ok.mp h
  cases same none_
  dsimp only at h
  obtain ⟨⟨r2,st1⟩,adds,h⟩ := bind_ok.mp h
  cases r2 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  dsimp only at h
  replace h := otherwise Bool.false_ne_true h
  obtain ⟨fresh,worked_,h⟩ := bind_ok.mp h
  obtain ⟨q,filled,h⟩ := bind_ok.mp h
  -- The state before anything is read.
  have marked : Marked st.bits.val st1.bits.val (names walk.defined.val) := by
    unfold bald_archive_extract.IdState.add_definitions at adds
    obtain ⟨_,start,adds⟩ := bind_ok.mp adds
    cases same start
    exact definitions_ok gives_vec adds
  have none_ : ∀ a, offers lazy a = none := fun a => by simp [offers,nobody_ok nobody,member]
  have empty : ∀ {bools}, Shows spot ⟨[],⟨st1,lazy,⟨[]⟩,⟨[]⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize,alloc.vec.Vec.new _,bools,alloc.vec.Vec.new _,⟨[]⟩,
      alloc.vec.Vec.new _,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩,⟨[]⟩⟩,0#usize,64#usize⟩ (opening (names walk.defined.val)) := by
    intro bools
    refine ⟨fun id => ?_,fun id => ?_,fun id => (none_ id).symm,fun id => ?_,.nil,fun l => ?_,fun id => ?_,fun id o get => ?_,fun m => ?_,?_,rfl,⟨?_,fun id => ?_,?_,?_⟩⟩
    · rw [(marked id).1,zeros_ok zeros]; simp [opening]
    · rw [(marked id).2,zeros_ok zeros]; rfl
    · simp [settledAt,nobody_ok nobody,opening]
    · simp [opening]
    · rw [none_]; simp [provided,nobody_ok nobody]
    · exact (same get).symm
    · simp [opening]
    · simp [opening,alloc.vec.Vec.new]
    · rfl
    · simp [opening]
    · simp [alloc.vec.Vec.new]
    · rfl
  have worked : Worked spot jobs walk.command_line.val fresh.val := by
    have skims := ahead_ok wide worked_
    rw [deref_val] at skims
    exact worked_from (fun i r is => by rw [news]; exact is) once enters [] [] fresh.val rfl (by simp [definedBy]) (by simp [neededBy]) skims
  have shows := fill_ok filled empty enters worked
  obtain ⟨⟨r3,d1,b1,q1⟩,first,h⟩ := bind_ok.mp h
  cases r3 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  -- The state in which the queue starts.
  have queue : ∀ (l : List Job) (s : State), (l.foldl (enter spot.whole) s).queue = s.queue ++ l := fun l => by
    induction l with
    | nil => simp
    | cons j l ih => intro s; rw [List.foldl_cons,ih]; cases j <;> simp [enter]
  have needless : (jobs.foldl (enter spot.whole) (opening (names walk.defined.val))).needed = fun _ => false :=
    PeQueue.fold_same State.needed (fun s j => by unfold enter; split <;> rfl) jobs _
  have empty_ : (jobs.foldl (enter spot.whole) (opening (names walk.defined.val))).provider = fun _ => none :=
    PeQueue.fold_same State.provider (fun s j => by unfold enter; split <;> rfl) jobs _
  -- The command line has no members of libraries.
  have none_waits : ∀ m id, Job.member m id ∉ jobs := fun m id => by
    clear * - enters
    generalize walk.command_line.val = steps at enters
    induction enters with
    | nil => simp
    | cons one _ ih => rw [List.mem_cons]; rintro (rfl | mem); cases one; exact ih mem
  have held : Held spot good _ load (jobs.foldl (enter spot.whole) (opening (names walk.defined.val))) :=
    ⟨shows,(fun id n => absurd (show (fun _ => false) id = true from needless ▸ n) Bool.false_ne_true),by rw [news]; exact ahead_start (by rw [queue]; rfl),
      ⟨fun id m is => absurd (show (none : Option Member) = some m by rw [empty_] at is; exact is) (by simp),fun m id mem => by rw [queue] at mem; exact absurd mem (none_waits m id)⟩,begins⟩
  obtain ⟨kept,t,u,files,libraries,held⟩ := first_ok wide (x := ⟨names walk.deferred_libraries.val,names walk.stage_two.val,names optional.val⟩) rfl
    (supplied _ rfl rfl rfl) first held
  dsimp only at h
  obtain ⟨⟨q2,d2,b2⟩,keep,h⟩ := bind_ok.mp h
  replace keep := otherwise Bool.false_ne_true keep
  cases same keep
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨r4,d3,b3,q3⟩,later,h⟩ := bind_ok.mp h
  cases r4 with
  | Err e =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,err,h⟩ := bind_ok.mp h
    cases same h
    exact (residual_err err rfl).elim
  | Ok n =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  dsimp only at h
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases same h
  rw [fallbacks] at later
  have opened : Asked spot.w W (fun _ => False) (opening (names walk.defined.val)) :=
    ⟨fun _ on => (Bool.false_ne_true on).elim,fun _ _ mem => (List.not_mem_nil mem).elim,fun _ _ is => (nomatch is),fun _ p => (Bool.false_ne_true p).elim,
      fun _ n => (Bool.false_ne_true n).elim⟩
  have asked := Asked.drains true_ libraries (asks_asked _ (Asked.drains true_ files (enter_asked given enters opened)))
  have aliased : ∀ id, u.aliased id = false := fun id => by
    rw [drains_aliased libraries,(PeQueue.asks_same _ _).2.1,drains_aliased files,enter_aliased]; rfl
  obtain ⟨v,z,rounds,chains,held⟩ := later_ok wide true_ (x := ⟨names walk.deferred_libraries.val,names walk.stage_two.val,names optional.val⟩) rfl rfl
    (supplied d1 kept.1 kept.2.1 kept.2.2) later held asked aliased
  exact ⟨z,⟨files,libraries,rounds,chains⟩,held.shows.order⟩
end
#print axioms walk_ok

end PeQueueRust
