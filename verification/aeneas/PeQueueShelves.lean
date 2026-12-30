import PeQueueLarge

/-! The members that large libraries fetch come into the queue library by library (`queue_fetches`), and `read_libraries` as a whole. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member)
open PeLevelRust (add_checked add_usize cast_long)

/-- One library's part of the fetches. -/
theorem own_ok (wide : System.Platform.numBits = 64) {fetches : Slice (Std.U32 × Std.Usize)} {entries : alloc.vec.Vec Entry} {start stop next next' : Std.Usize}
    {own : alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64)))} (h : queue_fetches_loop0_loop0 next fetches entries start stop (alloc.vec.Vec.new _) = ok (next',own))
    {pre mine rest : List (Nat × Nat)} (all : fetches.val.map numbers = pre ++ mine.map (fun p => (start.val + p.1,p.2)) ++ rest) (next_ : next.val = pre.length)
    (stop_ : stop.val = start.val + entries.val.length) (inside : ∀ p ∈ mine, ∃ x, entries.val[p.1]? = some x ∧ p.2 = x.1.val) (after : ∀ p ∈ rest, stop.val ≤ p.1) :
    next'.val = pre.length + mine.length ∧ own.val.map fetched = mine.filterMap (fun p => (entries.val.map entry)[p.1]?) ∧ ∀ e ∈ own.val, entries.val[e.1.val]? = some e.2 := by
  unfold queue_fetches_loop0_loop0 at h
  refine PartialLoop.returns
    (fun x : Std.Usize × alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) => ∃ a c, mine = a ++ c ∧ x.1.val = pre.length + a.length ∧
      x.2.val.map fetched = a.filterMap (fun p => (entries.val.map entry)[p.1]?) ∧ ∀ e ∈ x.2.val, entries.val[e.1.val]? = some e.2)
    (fun x : Std.Usize × alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) => x.1.val = pre.length + mine.length ∧
      x.2.val.map fetched = mine.filterMap (fun p => (entries.val.map entry)[p.1]?) ∧ ∀ e ∈ x.2.val, entries.val[e.1.val]? = some e.2)
    ?_ ⟨[],mine,rfl,by simpa using next_,by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩ h
  rintro ⟨n,o⟩ r ⟨a,c,is,n_,here,places⟩ run
  dsimp only at n_ here places run
  unfold queue_fetches_loop0_loop0.body at run
  obtain ⟨x,get,run⟩ := bind_ok.mp run
  have get : fetches.val[n.val]? = x := by simpa [core.slice.Slice.get,core.slice.index.Usize.get] using get
  have shown : x.map numbers = (c.map (fun p => (start.val + p.1,p.2)) ++ rest)[0]? := by
    rw [← get,← List.getElem?_map,all,is,n_,List.map_append,List.append_assoc,List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_right (by simp)]
    simp
  cases c with
  | nil =>
    have done_ : mine = a := by rw [is,List.append_nil]
    have result : n.val = pre.length + mine.length ∧ o.val.map fetched = mine.filterMap (fun p => (entries.val.map entry)[p.1]?) ∧ ∀ e ∈ o.val, entries.val[e.1.val]? = some e.2 := by
      rw [done_]; exact ⟨n_,here,places⟩
    cases x with
    | none => cases same run; exact result
    | some p =>
      obtain ⟨entry_,id⟩ := p
      have : stop.val ≤ entry_.val := by
        simp only [Option.map_some,List.map_nil,List.nil_append] at shown
        exact after _ (List.mem_of_getElem? shown.symm)
      obtain ⟨i,cast,run⟩ := bind_ok.mp run
      have cast : i.val = entry_.val := by rw [← same cast]; exact cast_long wide _
      rw [ite_eq_right (by show ¬i.val < stop.val; omega)] at run
      cases same run; exact result
  | cons y c =>
    obtain ⟨z,there,name_⟩ := inside y (by rw [is]; simp)
    have lt := (List.getElem?_eq_some_iff.mp there).1
    cases x with
    | none => simp at shown
    | some p =>
    obtain ⟨entry_,id⟩ := p
    have shown : (entry_.val,id.val) = (start.val + y.1,y.2) := by simpa [numbers] using shown
    obtain ⟨e_,id_⟩ := Prod.mk.inj shown
    obtain ⟨i,cast,run⟩ := bind_ok.mp run
    have cast : i.val = entry_.val := by rw [← same cast]; exact cast_long wide _
    rw [ite_eq_left (by show i.val < stop.val; omega)] at run
    obtain ⟨i1,cast1,run⟩ := bind_ok.mp run
    have cast1 : i1.val = entry_.val := by rw [← same cast1]; exact cast_long wide _
    obtain ⟨at_,minus,run⟩ := bind_ok.mp run
    have at_is : at_.val = y.1 := by
      have : at_.val = i1.val - start.val := by
        first
        | exact PeLevelRust.place_ok minus (by omega)
        | exact PeLevelRust.place_wraps minus (by omega)
      omega
    obtain ⟨⟨id2,m⟩,read,run⟩ := bind_ok.mp run
    have read := index_vec read
    obtain ⟨o1,push,run⟩ := bind_ok.mp run
    obtain ⟨n1,add,run⟩ := bind_ok.mp run
    cases same run
    have push := PartialLoop.pushed _ push
    rw [at_is,there] at read
    obtain rfl := Option.some.inj read
    have ids : id = id2 := UScalar.eq_of_val_eq (id_.trans name_)
    subst ids
    have next1 : n1.val = n.val + 1 := by
      first
      | exact add_checked add
      | exact add_usize wide add (by
          have := (List.getElem?_eq_some_iff.mp get).1
          have := fetches.property
          have max_ : Std.Usize.max = 2^64-1 := by simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits,wide]
          show n.val + 1 < 2^64
          omega)
    refine ⟨a ++ [y],c,by rw [is]; simp,by rw [next1,n_]; simp [Nat.add_assoc],?_,fun e mem => ?_⟩
    · dsimp only
      rw [push,List.map_append,here,List.filterMap_append]
      congr 1
      simp [there,fetched]
    · dsimp only at mem
      rw [push] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact places e mem
      · cases List.mem_singleton.mp mem; dsimp only; rw [at_is]; exact there

theorem first_append (a b : List (Nat × Member)) (id : Nat) : State.first (a ++ b) id = (State.first a id).or (State.first b id) := by
  unfold State.first; rw [List.find?_append]

/-- The offers of some libraries as Bald has them. -/
def offered (l : List Shelf) : List (Nat × Member) := (shelved l).map entry

theorem offered_append (a b : List Shelf) : offered (a ++ b) = offered a ++ offered b := by unfold offered; rw [shelved_append,List.map_append]

variable {F : Type} {ni : core.ops.function.Fn F (Std.Usize × Std.Usize) (Slice Std.U8)} {f : F} {key : Nat → List Nat} {spot : Place}

theorem Indexed.same {slot : Std.Usize} {library : bald_pe_library_index.LibraryIndex} {ys : List (Nat × Member)} (h : Indexed key ni f slot library ys) (id : Nat) :
    State.first ys id = State.first (library.entries.val.map entry) id := by
  by_cases e : library.positions.val = []
  · rw [h.given e]
  · exact h.first e id

theorem offered_first : ∀ {l : List Shelf}, (∀ x ∈ l, Indexed key ni f x.1 x.2 (spot.w.index x.1.val)) → ∀ id,
    State.first (l.flatMap fun x => spot.w.index x.1.val) id = State.first (offered l) id
  | [], _, _ => rfl
  | x::l, h, id => by
    rw [List.flatMap_cons,first_append,(h x List.mem_cons_self).same,offered_first (l := l) (fun y m => h y (List.mem_cons_of_mem _ m))]
    rw [show offered (x::l) = x.2.entries.val.map entry ++ offered l from offered_append [x] l |>.trans (by simp [offered,shelved]),first_append]

/-- **`queue_fetches`**: library by library, as if each were read alone. `u` has the names as they are in the end. -/
theorem queue_fetches_ok (wide : System.Platform.numBits = 64) {q r : Queue} {libraries : Slice Shelf} {starts : Slice Std.Usize} {fetches : Slice (Std.U32 × Std.Usize)}
    (indexed : ∀ x ∈ libraries.val, Indexed key ni f x.1 x.2 (spot.w.index x.1.val)) (small : (shelved libraries.val).length < 2^32)
    (starts_ : ∀ (k : Nat) (x : Std.Usize), starts.val[k]? = some x → x.val = min Std.Usize.max (shelved (libraries.val.take k)).length)
    (h : queue_fetches ni q libraries starts fetches f = ok r) {s u : State} (all : fetches.val.map numbers = s.spots (offered libraries.val)) (shows : Shows spot q (queued u s.queue)) :
    Shows spot r (queued u ((libraries.val.flatMap fun x => spot.w.index x.1.val).foldl State.offer s).queue) := by
  unfold queue_fetches at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨⟨vd,sel,i1,i2⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold queue_fetches_loop0 at ran
  have whole : ForLoops.numbered (⟨⟨libraries,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Shelf)) = libraries.val.zipIdx := by simp [ForLoops.numbered,ForLoops.left]
  let after := fun seen : List Shelf => (seen.flatMap fun x => spot.w.index x.1.val).foldl State.offer s
  refine ForLoops.over (rem := ForLoops.numbered)
    (inv := fun seen (x : List Task × Selection × Std.Usize × Std.Usize × Std.Usize) =>
      x.2.2.2.2.val = (s.spots (offered (seen.map (·.1)))).length ∧ Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩ (queued u (after (seen.map (·.1))).queue))
    (post := fun x : List Task × Selection × Std.Usize × Std.Usize => Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ (queued u (after libraries.val).queue)) ran
    ⟨rfl,shows⟩ ?_
  rintro seen jt ⟨ts,sel,n1,n2,next⟩ r cut ⟨next_,sofar⟩ run
  dsimp only at next_ sofar run
  unfold queue_fetches_loop0.body at run
  obtain ⟨⟨o,it'⟩,read,run⟩ := bind_ok.mp run
  have read := ForLoops.reads_numbered _ _ _ read
  cases o with
  | none =>
    cases same run
    refine ⟨read,fun x => ?_⟩
    rw [whole] at x
    simpa using x.2
  | some x =>
    obtain ⟨at_,slot,library⟩ := x
    dsimp only at read run
    rw [whole,read] at cut
    -- Which library this is.
    have parts : ∃ rest, libraries.val = seen.map (·.1) ++ (slot,library) :: rest := by
      have := congrArg (List.map (·.1)) cut
      rw [List.map_append,List.map_cons,List.zipIdx_map_fst] at this
      exact ⟨_,this⟩
    have place : at_.val = (seen.map (·.1)).length := by
      have : libraries.val.zipIdx[seen.length]? = some ((slot,library),at_.val) := by rw [cut]; simp
      rw [List.getElem?_zipIdx] at this
      obtain ⟨y,_,e⟩ := Option.map_eq_some_iff.mp this
      have := (Prod.mk.inj e).2
      rw [List.length_map]; omega
    obtain ⟨rest,parts⟩ := parts
    generalize d_ : seen.map (·.1) = done_ at *
    obtain ⟨start,get,run⟩ := bind_ok.mp run
    have start_ : start.val = (offered done_).length := by
      have get : starts.val[at_.val]? = some start := by
        unfold Slice.index_usize at get
        split at get
        · simp at get
        · rename_i y e; cases same get; exact e
      have := starts_ _ _ get
      rw [place,parts,List.take_left] at this
      rw [parts,shelved_append,List.length_append] at small
      have max_ : Std.Usize.max = 2^64-1 := by simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits,wide]
      unfold offered; rw [List.length_map]; omega
    have total : (offered done_).length + library.entries.val.length < 2^32 := by
      rw [parts,shelved_append,show shelved ((slot,library)::rest) = library.entries.val ++ shelved rest from rfl,List.length_append,List.length_append] at small
      unfold offered; rw [List.length_map]; omega
    obtain ⟨stop,add,run⟩ := bind_ok.mp run
    have stop_ : stop.val = start.val + library.entries.val.length := by
      have len : (alloc.vec.Vec.len library.entries).val = library.entries.val.length := by simp
      rw [← len]
      first
      | exact add_checked add
      | exact add_usize wide add (by rw [len]; omega)
    obtain ⟨⟨next1,own⟩,inner,run⟩ := bind_ok.mp run
    obtain ⟨q1,put,run⟩ := bind_ok.mp run
    cases same run
    have mine := indexed (slot,library) (by rw [parts]; simp)
    have others : ∀ x ∈ done_, Indexed key ni f x.1 x.2 (spot.w.index x.1.val) := fun x m => indexed x (by rw [parts]; exact List.mem_append_left _ m)
    have dues : ∀ id, ((offered done_).foldl State.offer s).due id = (after done_).due id := fun id => (State.due_same (offered_first others) (fun _ => rfl) id).symm
    have one : offered ((slot,library)::rest) = library.entries.val.map entry ++ offered rest := (offered_append [(slot,library)] rest).trans (by simp [offered,shelved])
    rw [parts,offered_append,State.spots_append,one,State.spots_append,List.map_append,← List.append_assoc] at all
    rw [show (offered done_).length = start.val from start_.symm] at all
    obtain ⟨next1_,took,places⟩ := own_ok wide inner all next_ stop_ (fun p mem => by
        obtain ⟨x,at_,name_,_⟩ := State.spots_lt p mem
        rw [List.getElem?_map] at at_
        obtain ⟨y,there,rfl⟩ := Option.map_eq_some_iff.mp at_
        exact ⟨y,there,name_⟩) (fun p mem => by
        obtain ⟨p1,m1,rfl⟩ := List.mem_map.mp mem
        obtain ⟨p2,m2,rfl⟩ := List.mem_map.mp m1
        dsimp only
        rw [stop_,List.length_map]; omega)
    rw [← State.fetches_spots,State.fetches_due dues] at took
    obtain ⟨fs,shows1,is⟩ := fetch_all_ok (s := after done_) (u := queued u (after done_).queue) mine took places put sofar
    refine ⟨_,read,?_,?_⟩
    · show next1.val = _
      rw [List.map_append,d_,List.map_cons,List.map_nil,offered_append,State.spots_append,List.length_append,List.length_map,next1_]
      rw [show offered [(slot,library)] = library.entries.val.map entry by simp [offered,shelved]]
    · show Shows spot _ (queued u (after ((seen ++ [((slot,library),at_.val)]).map (·.1))).queue)
      have : (after ((seen ++ [((slot,library),at_.val)]).map (·.1))).queue = (after done_).queue ++ fs.map (fun x => .member x.2 x.1) := by
        show (List.foldl State.offer s _).queue = _
        rw [List.map_append,d_,List.map_cons,List.map_nil,List.flatMap_append,List.foldl_append,
          show [((slot,library) : Shelf)].flatMap (fun x => spot.w.index x.1.val) = spot.w.index slot.val by simp]
        rw [show (spot.w.index slot.val).foldl State.offer (after done_) = _ from is]
        rfl
      rw [this]; exact shows1
#print axioms queue_fetches_ok

/-! ## All names together -/

/-- A fetch of all libraries in one number, in the order in which Bald sorts. -/
def fetchKey (x : Std.U32 × Std.Usize) : Nat := x.1.val*2^64 + x.2.val

theorem fetchKey_ok (wide : System.Platform.numBits = 64) (a b : Std.U32 × Std.Usize) :
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdUsize).cmp a b = ok (compare (fetchKey a) (fetchKey b)) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  have us : ∀ x : Std.Usize, x.val < 2^64 := fun x => by have := x.hBounds; simpa [UScalarTy.numBits,wide] using this
  have := us a2; have := us b2
  unfold fetchKey
  dsimp only
  rw [PeLevelRust.compare_packed (B := 2^64) (by omega) (by omega)]
  simp only [core.tuple.OrdPair.cmp]
  cases one : compare a1.val b1.val <;> cases two : compare a2.val b2.val <;> simp [liftFun2,Ordering.then,one,two]

/-- The names that are open to a member. -/
def openTo (s : State) (id : Nat) : Bool := !s.defined id && (s.provider id).isNone
def asked (s : State) (id : Nat) : Bool := !s.defined id && s.needed id

theorem ids_offered (l : List Shelf) : State.ids (offered l) = (shelved l).map (·.1.val) := by
  unfold State.ids offered; rw [List.map_map]; rfl

theorem find_place {l : List (Nat × Member)} {id k : Nat} (h : (State.ids l).findIdx? (· = id) = some k) : ∃ m, l[k]? = some (id,m) ∧ State.first l id = some (id,m) ∧ id ∉ State.ids (l.take k) := by
  obtain ⟨lt,is,before⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have lt' : k < l.length := by simpa [State.ids] using lt
  have is : l[k].1 = id := by simpa [State.ids] using is
  have none_ : id ∉ State.ids (l.take k) := by
    intro mem
    obtain ⟨x,mem,e⟩ := List.mem_map.mp mem
    obtain ⟨j,lj,rfl⟩ := List.getElem_of_mem mem
    have lj' : j < k := by rw [List.length_take] at lj; omega
    have := before j lj'
    simp only [State.ids,List.getElem_map,decide_eq_true_eq] at this
    rw [List.getElem_take] at e
    exact this e
  refine ⟨l[k].2,by rw [List.getElem?_eq_getElem lt',← is],?_,none_⟩
  unfold State.first
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp,k,lt',by rw [← is],fun j lj => ?_⟩
  have := before j lj
  simpa [State.ids] using this

theorem find_none {l : List (Nat × Member)} {id : Nat} (h : (State.ids l).findIdx? (· = id) = none) : State.first l id = none ∧ id ∉ State.ids l := by
  have h := List.findIdx?_eq_none_iff.mp h
  have no : id ∉ State.ids l := fun mem => by simpa using h id mem
  refine ⟨?_,no⟩
  unfold State.first
  rw [List.find?_eq_none]
  intro x mem
  simp only [decide_eq_true_eq]
  exact fun e => no (List.mem_map.mpr ⟨x,mem,e⟩)

/-- What becomes of each name. -/
structure Dealt (s : State) (l : List (Nat × Member)) (p p' : Providers) : Prop where
  offers : ∀ id, offers p' id = if s.defined id = false ∧ s.provider id = none then (State.first l id).map (·.2) else s.provider id
  settled : ∀ id, settledAt p' id = (s.settled id || decide (id ∈ (s.fetches l).map (·.1)))
  sound : Sound p'

theorem dealt_ok {spot : Place} {q : Queue} {s : State} (shows : Shows spot q s) {p' : Providers} {l : List (Nat × Member)} {first : List Std.U32} {n : Nat}
    (few : ∀ id ∈ State.ids l, id < n) (places : ∀ id < n, entryAt first id = placeOf (openTo s) (State.ids l) id)
    (low : ∀ id < n, openTo s id = true → ∀ k, (State.ids l).findIdx? (· = id) = some k → k < 2^32-1)
    {M : Nat → Nat × Nat} (member_ : ∀ k x, l[k]? = some x → M k = x.2) (names_ : q.selection.lazy.words.val.length = n) (spilled : p'.spilled = q.selection.lazy.spilled)
    (len : p'.words.val.length = q.selection.lazy.words.val.length)
    (gave : ∀ id < n, Gave M (asked s) (entryAt first id) id (word q.selection.lazy id) (word p' id)) : Dealt s l q.selection.lazy p' := by
  have old : ∀ id, s.settled id = decide (word q.selection.lazy id &&& 2^63 ≠ 0) := shows.settled
  have due_ : ∀ id, s.due id = (openTo s id && (decide (word q.selection.lazy id &&& 2^63 = 0) && asked s id)) := fun id => by
    unfold State.due openTo asked
    rw [old]
    cases s.defined id <;> cases s.provider id <;> cases s.needed id <;> simp
  have fetched_ : ∀ id, id ∈ (s.fetches l).map (·.1) ↔ s.due id = true ∧ (State.first l id).isSome = true := fun id => by
    simp only [List.mem_map]
    constructor
    · rintro ⟨x,mem,rfl⟩
      obtain ⟨a,b⟩ := (State.fetches_mem l s x).mp mem
      exact ⟨a,by rw [b]; rfl⟩
    · rintro ⟨a,b⟩
      obtain ⟨x,is⟩ := Option.isSome_iff_exists.mp b
      have : x.1 = id := by have := List.find?_some is; simpa using this
      exact ⟨x,(State.fetches_mem l s x).mpr ⟨this ▸ a,this ▸ is⟩,this⟩
  -- A name that stays as it is.
  have stays : ∀ id, word p' id = word q.selection.lazy id → (openTo s id = true → State.first l id = none) →
      (offers p' id = if s.defined id = false ∧ s.provider id = none then (State.first l id).map (·.2) else s.provider id) ∧
        settledAt p' id = (s.settled id || decide (id ∈ (s.fetches l).map (·.1))) ∧ (offers p' id).isSome = provided p' id := fun id same_ none_ => by
    have off : offers p' id = s.provider id := by rw [shows.provider id]; unfold offers; rw [same_,spilled]
    refine ⟨?_,?_,?_⟩
    · rw [off]
      split
      · rename_i free
        rw [none_ (by unfold openTo; rw [free.1,free.2]; rfl),free.2]; rfl
      · rfl
    · have : id ∉ (s.fetches l).map (·.1) := fun mem => by
        obtain ⟨a,b⟩ := (fetched_ id).mp mem
        rw [due_,Bool.and_eq_true] at a
        rw [none_ a.1] at b; cases b
      rw [decide_eq_false this,Bool.or_false,old]; unfold settledAt; rw [same_]
    · rw [off,shows.provider id,shows.sound id]; unfold provided; rw [same_]
  have each : ∀ id, (offers p' id = if s.defined id = false ∧ s.provider id = none then (State.first l id).map (·.2) else s.provider id) ∧
      settledAt p' id = (s.settled id || decide (id ∈ (s.fetches l).map (·.1))) ∧ (offers p' id).isSome = provided p' id := by
    intro id
    by_cases lt : id < n
    · have gave := gave id lt
      have place := places id lt
      unfold placeOf at place
      cases o : openTo s id with
      | false =>
        rw [o] at place
        have place : entryAt first id = 2^32-1 := place
        unfold Gave at gave
        rw [ite_eq_left place] at gave
        exact stays id gave fun x => by rw [o] at x; cases x
      | true =>
        rw [o,ite_eq_left rfl] at place
        cases f : (State.ids l).findIdx? (· = id) with
        | none =>
          rw [f] at place
          have place : entryAt first id = 2^32-1 := place
          unfold Gave at gave
          rw [ite_eq_left place] at gave
          exact stays id gave fun _ => (find_none f).1
        | some k =>
          rw [f] at place
          have less := low id lt o k f
          have place : entryAt first id = k := place
          obtain ⟨m,at_,first_,_⟩ := find_place f
          rw [place] at gave
          unfold Gave at gave
          rw [ite_eq_right (by omega),member_ k _ at_] at gave
          obtain ⟨hs,ho,w_⟩ := gave
          have hs : m.1 < 2^19 := hs
          have ho : m.2 < 2^43 := ho
          -- The high bit, and the member below it.
          obtain ⟨a,a_,high⟩ : ∃ a, word p' id = a &&& 2^63 ||| (m.1*2^43+m.2) ∧
              (a &&& 2^63 ≠ 0 ↔ word q.selection.lazy id &&& 2^63 ≠ 0 ∨ asked s id = true) := by
            by_cases c : word q.selection.lazy id &&& 2^63 = 0 ∧ asked s id = true
            · refine ⟨2^63,by rw [w_,ite_eq_left c]; rfl,?_⟩
              exact ⟨fun _ => .inr c.2,fun _ => by decide⟩
            · refine ⟨word q.selection.lazy id,by rw [w_,ite_eq_right c],?_⟩
              constructor
              · exact .inl
              · rintro (x | x)
                · exact x
                · exact fun z => c ⟨z,x⟩
          have off : offers p' id = some m := by unfold offers; rw [a_,member_packed _ _ hs ho]
          have free : s.defined id = false ∧ s.provider id = none := by
            unfold openTo at o
            simpa using o
          have small : m.1*2^43+m.2 < 2^63 := by omega
          refine ⟨?_,?_,?_⟩
          · rw [off,ite_eq_left free,first_]; rfl
          · unfold settledAt
            rw [a_,word_high _ small,old,Bool.eq_iff_iff]
            simp only [Bool.or_eq_true,decide_eq_true_eq]
            rw [high,fetched_,first_,due_,o]
            simp only [Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_some,and_true]
            tauto
          · rw [off]
            unfold provided
            rw [a_,word_low _ small]
            simp; omega
    · have beyond : ∀ r : Providers, r.words.val.length = n → word r id = 2^63-1 := fun r e => by
        unfold word; rw [List.getElem?_eq_none_iff.mpr (by omega)]; rfl
      refine stays id ((beyond _ (len.trans names_)).trans (beyond _ names_).symm) fun _ => ?_
      refine (find_none ?_).1
      rw [List.findIdx?_eq_none_iff]
      intro x mem
      have := few x mem
      simp only [decide_eq_false_iff_not]; omega
  exact ⟨fun id => (each id).1,fun id => (each id).2.1,fun id => (each id).2.2⟩
end PeQueueRust
