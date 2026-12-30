import PeQueueFile
import PeQueueSorted
import ParLaws

/-! What Bald does when it reads a library for `lld-link` (`Queue::read_library`). -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member)

/-- The state, with another queue. -/
def queued (s : State) (q : List PeQueue.Job) : State := {s with queue := q}

/-- An entry of a library's index, as the model has it. -/
def entry (e : Std.Usize × (Std.Usize × Std.U64)) : Nat × Member := (e.1.val,(e.2.1.val,e.2.2.val))

/-- One that is fetched. -/
def fetched (e : Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) : Nat × Member := entry e.2

theorem fetches_append (xs : List (Nat × Member)) (x : Nat × Member) : ∀ s : State,
    s.fetches (xs ++ [x]) = s.fetches xs ++ if (xs.foldl State.offer s).due x.1 then [x] else [] := by
  induction xs with
  | nil => intro s; rfl
  | cons a xs ih =>
    intro s
    rw [List.cons_append,State.fetches_cons,State.fetches_cons,List.foldl_cons,ih]
    split <;> simp

/-- The state after other offers and settled names, all else the same. -/
theorem Shows.relisted {spot} {q : Queue} {s : State} (shows : Shows spot q s) {p : Providers} {provider : Nat → Option Member} {settled : Nat → Bool}
    (offers_ : ∀ a, provider a = offers p a) (settled_ : ∀ a, settled a = settledAt p a) (sound : Sound p) :
    Shows spot {q with selection := {q.selection with lazy := p}} {s with provider, settled} :=
  ⟨shows.defined,shows.needed,offers_,settled_,shows.queue,shows.read,sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩

/-- **One entry of a library's index.** -/
theorem offer_step {spot} {q : Queue} {sel : Selection} {s : State} {slot : Std.Usize}
    {pairs : alloc.vec.Vec (Std.Usize × Bool)} (none_ : pairs.val = []) {v : alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64)))}
    {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.Usize × (Std.Usize × Std.U64)))} {out}
    (h : Selection.offer_loop.body slot pairs it sel v = ok out) (shows : Shows spot {q with selection := sel} s) :
    match it.iter.slice.val[it.iter.i]? with
    | none => out = .done (v,sel)
    | some e => ∃ it' sel' v', out = .cont (it',sel',v') ∧ it'.iter.slice = it.iter.slice ∧ it'.iter.i = it.iter.i + 1 ∧
        it'.count.val = it.count.val + 1 ∧ v'.val = v.val ++ (if s.due e.1.val then [(it.count,e)] else []) ∧
        Shows spot {q with selection := sel'} (queued (s.offer (entry e)) s.queue) := by
  unfold Selection.offer_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨o,it1⟩,next,h⟩ := bind_ok.mp h
  obtain ⟨⟨o1,i1⟩,inner,next⟩ := bind_ok.mp next
  obtain ⟨slice,no,yes⟩ := PartialLoop.next_element _ inner
  cases o1 with
  | none =>
    cases same next
    cases same h
    rw [List.getElem?_eq_none (no rfl).1]
  | some e =>
    obtain ⟨n,add,next⟩ := bind_ok.mp next
    cases same next
    obtain ⟨at_,step⟩ := yes e rfl
    rw [at_]
    have count : n.val = it.count.val + 1 := by
      have := UScalar.add_equiv it.count 1#usize
      rw [add] at this
      simpa using this.2.1
    obtain ⟨id,m⟩ := e
    dsimp only at h ⊢ slice step
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨p,grow,h⟩ := bind_ok.mp h
    obtain ⟨spill,words,_⟩ := grow_ok grow
    have offersAt : ∀ a, offers p a = offers sel.lazy a := fun a => by simp only [offers,spill,words]
    have settledAt_ : ∀ a, settledAt p a = settledAt sel.lazy a := fun a => by simp only [settledAt,words]
    have sound : Sound p := fun a => by rw [offersAt]; simp only [provided,words]; exact shows.sound a
    have grown : Shows spot {q with selection := {sel with lazy := p}} (queued s s.queue) :=
      shows.relisted (fun a => by rw [offersAt]; exact shows.provider a) (fun a => by rw [settledAt_]; exact shows.settled a) sound
    obtain ⟨b,def_,h⟩ := bind_ok.mp h
    have def_ := is_defined_ok def_
    rw [← shows.defined] at def_
    subst def_
    -- Nothing happens to a name that is defined or offered already.
    have nothing : (s.defined id.val || (s.provider id.val).isSome) = true →
        s.due id.val = false ∧ s.offer (entry (id,m)) = s := fun on => by
      refine ⟨?_,by unfold State.offer entry; rw [ite_eq_left on]⟩
      unfold State.due
      cases d : s.defined id.val with
      | true => simp
      | false => rw [d,Bool.false_or] at on; cases o : s.provider id.val with
        | none => rw [o] at on; cases on
        | some _ => simp
    cases d : s.defined id.val with
    | true =>
      rw [d] at h
      cases same h
      obtain ⟨a,b⟩ := nothing (by simp [d])
      rw [a,b]
      exact ⟨_,_,_,rfl,slice,step,count,by simp,grown⟩
    | false =>
    rw [d] at h
    obtain ⟨b1,prov,h⟩ := bind_ok.mp h
    have prov := provides_ok prov
    rw [← sound,offersAt,← shows.provider] at prov
    subst prov
    cases o : s.provider id.val with
    | some _ =>
      rw [o] at h
      cases same h
      obtain ⟨a,b⟩ := nothing (by simp [o])
      rw [a,b]
      exact ⟨_,_,_,rfl,slice,step,count,by simp,grown⟩
    | none =>
    rw [o] at h
    obtain ⟨o1,got,h⟩ := bind_ok.mp h
    have got : o1 = none := by
      have : pairs.val[it.count.val]? = o1 := by
        simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using got
      rw [← this,none_]; rfl
    subst got
    obtain ⟨_,copied,h⟩ := bind_ok.mp h
    cases same copied
    obtain ⟨p2,provide,h⟩ := bind_ok.mp h
    obtain ⟨here,others,settled2,sound2⟩ := provide_ok provide sound
    -- Without an ARM64EC spelling.
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨b2,ref,h⟩ := bind_ok.mp h
    have ref := referenced_ok ref
    rw [← shows.defined,d,← shows.needed] at ref
    have ref : b2 = s.needed id.val := by simpa using ref
    subst ref
    have set2 : ∀ a, settledAt p2 a = s.settled a := fun a => by rw [settled2,settledAt_]; exact (shows.settled a).symm
    have prov2 : ∀ a, (if a = id.val then some (m.1.val,m.2.val) else s.provider a) = offers p2 a := fun a => by
      by_cases e : a = id.val
      · subst e; rw [here]; simp
      · rw [others a e,offersAt,← shows.provider]; simp [e]
    have offer : ∀ q0, queued (s.offer (entry (id,m))) q0 = {queued s q0 with
        provider := fun a => if a = id.val then some (m.1.val,m.2.val) else s.provider a
        settled := fun a => s.settled a || (decide (a = id.val) && s.due id.val)} := fun q0 => by
      rw [State.offer_eq]
      unfold queued entry
      dsimp only
      congr 1
      funext a
      by_cases e : a = id.val
      · subst e; simp [d,o]
      · simp [e]
    have due : s.due id.val = (s.needed id.val && !s.settled id.val) := by simp [State.due,d,o]
    -- It is not fetched.
    have quiet : s.due id.val = false → out = .cont (⟨i1,n⟩,{sel with lazy := p2},v) →
        ∃ it' sel' v', out = .cont (it',sel',v') ∧ it'.iter.slice = it.iter.slice ∧ it'.iter.i = it.iter.i + 1 ∧
          it'.count.val = it.count.val + 1 ∧ v'.val = v.val ++ (if s.due id.val then [(it.count,(id,m))] else []) ∧
          Shows spot {q with selection := sel'} (queued (s.offer (entry (id,m))) s.queue) := fun no e => by
      refine ⟨_,_,_,e,slice,step,count,by simp [no],?_⟩
      rw [offer]
      exact shows.relisted prov2 (fun a => by rw [set2,no]; simp) sound2
    cases r : s.needed id.val with
    | false =>
      rw [r] at h
      cases same h
      exact quiet (by simp [due,r]) rfl
    | true =>
    rw [r] at h
    obtain ⟨b3,set3,h⟩ := bind_ok.mp h
    have set3 : b3 = s.settled id.val := by
      obtain ⟨w,at_,e⟩ := settled_bit set3
      rw [← set2]
      simp only [settledAt,word,at_,Option.map_some,Option.getD_some,e]
    subst set3
    cases t : s.settled id.val with
    | true =>
      rw [t] at h
      cases same h
      exact quiet (by simp [due,t]) rfl
    | false =>
    rw [t] at h
    obtain ⟨p3,settle,h⟩ := bind_ok.mp h
    obtain ⟨v',push,h⟩ := bind_ok.mp h
    cases same h
    have yes : s.due id.val = true := by simp [due,r,t]
    obtain ⟨o3,s3⟩ := settle_offers settle
    refine ⟨_,_,_,rfl,slice,step,count,by rw [yes]; exact PartialLoop.pushed _ push,?_⟩
    rw [offer]
    exact shows.relisted (fun a => (prov2 a).trans (o3 a).symm) (fun a => by rw [s3,set2,yes,Bool.and_true,Bool.or_comm]) (settle_sound settle sound2)
/-- **`Selection::offer`** offers all names of the library, and gives those to fetch. -/
theorem offer_ok {spot} {q : Queue} {sel : Selection} {s : State} {slot : Std.Usize}
    {library : bald_pe_library_index.LibraryIndex} (none_ : library.pairs.val = []) {v}
    (h : Selection.offer q.selection slot library = ok (v,sel)) (shows : Shows spot q s) :
    Shows spot {q with selection := sel} (queued ((library.entries.val.map entry).foldl State.offer s) s.queue) ∧
      v.val.map fetched = s.fetches (library.entries.val.map entry) ∧ ∀ e ∈ v.val, library.entries.val[e.1.val]? = some e.2 := by
  unfold Selection.offer at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  unfold Selection.offer_loop at h
  have := PartialLoop.returns_any
    (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.Usize × (Std.Usize × Std.U64))) × Selection ×
        alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) =>
      let seen := (library.entries.val.take x.1.iter.i).map entry
      x.1.iter.slice = library.entries.deref ∧ x.1.count.val = x.1.iter.i ∧
        Shows spot {q with selection := x.2.1} (queued (seen.foldl State.offer s) s.queue) ∧
        x.2.2.val.map fetched = s.fetches seen ∧ ∀ e ∈ x.2.2.val, library.entries.val[e.1.val]? = some e.2)
    (fun x : alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) × Selection =>
      Shows spot {q with selection := x.2} (queued ((library.entries.val.map entry).foldl State.offer s) s.queue) ∧
        x.1.val.map fetched = s.fetches (library.entries.val.map entry) ∧ ∀ e ∈ x.1.val, library.entries.val[e.1.val]? = some e.2)
    ?_ ⟨rfl,rfl,by simpa [queued] using shows,by simp [State.fetches],by simp⟩ h
  · exact this
  rintro ⟨it,sel1,v1⟩ out ⟨slice,count,sofar,list,places⟩ one
  dsimp only at slice count sofar list places one
  have step := offer_step none_ one sofar
  rw [slice,deref_val] at step
  cases at_ : library.entries.val[it.iter.i]? with
  | none =>
    rw [at_] at step
    subst step
    have long : library.entries.val.length ≤ it.iter.i := List.getElem?_eq_none_iff.mp at_
    rw [List.take_of_length_le long] at sofar list
    exact ⟨sofar,list,places⟩
  | some e =>
    rw [at_] at step
    obtain ⟨it',sel',v',rfl,slice',i',count',pushed,shows'⟩ := step
    have next : (library.entries.val.take it'.iter.i).map entry = (library.entries.val.take it.iter.i).map entry ++ [entry e] := by
      rw [i',List.take_add_one,at_]; simp
    have twice : ∀ (t : State) (a b : List PeQueue.Job) (x : Nat × Member), queued ((queued t a).offer x) b = queued (t.offer x) b := fun t a b x => by
      rw [State.offer_eq,State.offer_eq]; rfl
    refine ⟨slice',by rw [count',count,i'],?_,?_,?_⟩
    · dsimp only
      rw [next,List.foldl_append]
      rw [twice] at shows'
      exact shows'
    · dsimp only
      rw [next,fetches_append,pushed,List.map_append,list]
      congr 1
      show List.map fetched (if ((_ : State).due e.1.val) = true then _ else _) = if ((_ : State).due e.1.val) = true then _ else _
      have : (queued (((library.entries.val.take it.iter.i).map entry).foldl State.offer s) s.queue).due e.1.val =
        (((library.entries.val.take it.iter.i).map entry).foldl State.offer s).due e.1.val := rfl
      rw [this]
      split <;> rfl
    · intro x m
      dsimp only at m
      rw [pushed] at m
      rcases List.mem_append.mp m with m | m
      · exact places x m
      · split at m
        · cases List.mem_singleton.mp m; rw [count]; exact at_
        · cases m

/-- The order of byte strings. -/
theorem bytes_ok : ∀ {a b : List Std.U8} {o : Ordering}, Slice.Insts.CoreCmpOrd.cmp.go core.cmp.OrdU8 a b = ok o →
    (o = .lt ↔ a.map (·.val) < b.map (·.val))
  | [], [], _, h => by cases same h; simp
  | [], _::_, _, h => by cases same h; simp
  | _::_, [], _, h => by cases same h; simp
  | x::a, y::b, o, h => by
    unfold Slice.Insts.CoreCmpOrd.cmp.go at h
    obtain ⟨f,one,h⟩ := bind_ok.mp h
    have one : f = compare x.val y.val := (same one).symm
    subst one
    rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
    split at h
    · rename_i e
      rw [bytes_ok h]
      have := Nat.compare_eq_eq.mp e
      simp [this]
    · rename_i ne
      cases same h
      have : x.val ≠ y.val := fun e => ne (Nat.compare_eq_eq.mpr e)
      simp [Nat.compare_eq_lt,this]

theorem bytes_run : ∀ a b : List Std.U8, ∃ o, Slice.Insts.CoreCmpOrd.cmp.go core.cmp.OrdU8 a b = ok o
  | [], [] => ⟨_,rfl⟩
  | [], _::_ => ⟨_,rfl⟩
  | _::_, [] => ⟨_,rfl⟩
  | x::a, y::b => by
    unfold Slice.Insts.CoreCmpOrd.cmp.go
    simp only [core.cmp.OrdU8,core.cmp.impls.OrdU8.cmp,Std.bind_ok]
    split
    · exact bytes_run a b
    · exact ⟨_,rfl⟩

theorem index_run {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize]
  split
  · rename_i none_; exact absurd (h.symm.trans none_) (by simp)
  · rename_i y is; rw [Option.some.inj (is.symm.trans h)]

/-- What Bald's index of a library stands for: `ys` are its names in the order in which reading it asks for them, and `key` spells each. -/
structure Indexed (key : Nat → List Nat) {F : Type} (name_ : core.ops.function.Fn F (Std.Usize × Std.Usize) (Slice Std.U8)) (f : F) (slot : Std.Usize)
    (library : bald_pe_library_index.LibraryIndex) (ys : List (Nat × Member)) : Prop where
  /-- Not an ARM64EC link. -/
  plain : library.pairs.val = []
  /-- A library that is read in the order of its index. -/
  given : library.positions.val = [] → ys = library.entries.val.map entry
  sorted : library.positions.val ≠ [] → ys.Pairwise fun a b => ¬key b.1 < key a.1
  first : library.positions.val ≠ [] → ∀ id, State.first ys id = State.first (library.entries.val.map entry) id
  apart : ∀ a ∈ library.entries.val, ∀ b ∈ library.entries.val, key a.1.val = key b.1.val → a.1.val = b.1.val
  names : library.positions.val ≠ [] → ∀ (i : Nat) e, library.entries.val[i]? = some e →
    ∃ p b, library.positions.val[i]? = some p ∧ name_.call f (slot,p) = ok b ∧ b.val.map (·.val) = key e.1.val

/-- **`Queue::fetch_all`** queues the members that a library loads at once, in the order of the names if it has one. `s` is the walk before the library
offers its names, and `u` what the queue shows by now. -/
theorem fetch_all_ok {spot} {key : Nat → List Nat} {F : Type}
    {name_ : core.ops.function.Fn F (Std.Usize × Std.Usize) (Slice Std.U8)} {f : F} {slot : Std.Usize} {library : bald_pe_library_index.LibraryIndex}
    {ys : List (Nat × Member)} (indexed : Indexed key name_ f slot library ys) {q r : Queue} {s u : State}
    {v : alloc.vec.Vec (Std.Usize × (Std.Usize × (Std.Usize × Std.U64)))} (fetches : v.val.map fetched = s.fetches (library.entries.val.map entry))
    (places : ∀ e ∈ v.val, library.entries.val[e.1.val]? = some e.2)
    (h : Queue.fetch_all name_ q slot library v f = ok r) (shows : Shows spot q u) : ∃ fs : List (Nat × Member),
      Shows spot r (queued u (u.queue ++ fs.map (fun x => .member x.2 x.1))) ∧
        ys.foldl State.offer s = queued ((library.entries.val.map entry).foldl State.offer s) (s.queue ++ fs.map (fun x => .member x.2 x.1)) := by
  unfold Queue.fetch_all at h
  obtain ⟨b,empty,h⟩ := bind_ok.mp h
  have empty : b = decide (library.positions.val = []) := by
    have := (same empty).symm
    rw [this]
    by_cases e : library.positions.val = [] <;> simp [e]
  obtain ⟨v1,order,h⟩ := bind_ok.mp h
  -- Whatever the order, the members come after what waits already.
  refine ⟨v1.val.map fetched,?_,?_⟩
  ·
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨vd,s1,n1,n2⟩,ran,h⟩ := bind_ok.mp h
    cases same h
    unfold Queue.fetch_all_loop at ran
    refine PartialLoop.returns_any
      (fun x : alloc.vec.into_iter.IntoIter (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) × List Task × Selection × Std.Usize × Std.Usize =>
        ∃ seen, v1.val.map fetched = seen ++ x.1.val.map fetched ∧
          Shows spot ⟨x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩ (queued u (u.queue ++ seen.map (fun x => .member x.2 x.1))))
      (fun x : List Task × Selection × Std.Usize × Std.Usize =>
        Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ (queued u (u.queue ++ (v1.val.map fetched).map (fun x => .member x.2 x.1))))
      ?_ ⟨[],by simp,by simpa [queued] using shows⟩ ran
    rintro ⟨i,vd,sel,n1,n2⟩ out ⟨seen,all,sofar⟩ one
    dsimp only at one sofar all
    unfold Queue.fetch_all_loop.body at one
    obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
    unfold alloc.vec.into_iter.IteratorIntoIter.next at next
    split at next
    · rename_i none_
      cases same next
      cases same one
      rw [all,none_]
      simpa using sofar
    · rename_i x rest some_
      cases same next
      obtain ⟨at_,id,m⟩ := x
      obtain ⟨q1,fetch,one⟩ := bind_ok.mp one
      cases same one
      unfold Queue.fetch at fetch
      obtain ⟨_,_,fetch⟩ := bind_ok.mp fetch
      obtain ⟨_,push,fetch⟩ := bind_ok.mp fetch
      cases same push
      cases same fetch
      refine ⟨seen ++ [entry (id,m)],by
        have : i.val.map fetched = entry (id,m) :: rest.map fetched := by rw [some_]; rfl
        rw [all,this]; simp,?_⟩
      exact ⟨sofar.defined,sofar.needed,sofar.provider,sofar.settled,by
        have := push_ sofar.queue (.member m id)
        simpa [queued,entry,plainly] using this,sofar.read,sofar.sound,sofar.plain,sofar.pulled,sofar.order,sofar.anti,sofar.noted⟩
  · by_cases e : library.positions.val = []
    · rw [indexed.given e]
      rw [e,decide_eq_true rfl] at empty
      subst empty
      cases same order
      rw [fetches,State.offers_eq]; rfl
    · rw [decide_eq_false e] at empty
      subst empty
      obtain ⟨⟨sl,put⟩,borrow,order⟩ := bind_ok.mp order
      cases same borrow
      obtain ⟨out,sort,order⟩ := bind_ok.mp order
      cases same order
      -- The names decide.
      let below : (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) → (Std.Usize × (Std.Usize × (Std.Usize × Std.U64))) → Bool :=
        fun a b => decide (key a.2.1.val < key b.2.1.val)
      have named : ∀ x ∈ v.val, ∃ b, Queue.fetch_all.closure.Insts.CoreOpsFunctionFnTupleUsizeShared4SliceU8.call name_ (f,slot,library) x.1 = ok b ∧
          b.val.map (·.val) = key x.2.1.val := fun x m => by
        obtain ⟨p,b,at_,call,spells⟩ := indexed.names e x.1.val x.2 (places x m)
        refine ⟨b,?_,spells⟩
        exact bind_ok.mpr ⟨p,index_run at_,call⟩
      have order_ : bald_par.sort.Order (fun a b => do
          let (o,_) ← Queue.fetch_all.closure_1.Insts.CoreOpsFunctionFnMutPairShared11TupleUsizeUsizePairUsizeU64Shared12TupleUsizeUsizePairUsizeU64Ordering.call_mut
            name_ (f,slot,library) (a,b)
          ok o) v.val below := by
        refine ⟨fun a ha b hb => ?_,fun a _ b _ h => ?_,fun a _ b _ c _ h k => ?_⟩
        · obtain ⟨x,one,kx⟩ := named a ha
          obtain ⟨y,two,ky⟩ := named b hb
          obtain ⟨a1,a2,a3⟩ := a
          obtain ⟨b1,b2,b3⟩ := b
          obtain ⟨o,run⟩ := bytes_run x.val y.val
          refine ⟨o,?_,by rw [bytes_ok run,kx,ky]; simp [below]⟩
          exact bind_ok.mpr ⟨(o,(f,slot,library)),bind_ok.mpr ⟨x,one,bind_ok.mpr ⟨y,two,bind_ok.mpr ⟨o,run,rfl⟩⟩⟩,rfl⟩
        · simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at h ⊢
          exact lt_asymm h
        · simp only [below,decide_eq_false_iff_not,not_lt] at h k ⊢
          exact le_trans h k
      obtain ⟨out',run,is⟩ := ParLaws.stable_ok (s := v.slice) order_
      unfold alloc.slice.Slice.sort_by at sort
      have same_ : out = out' := same (sort.symm.trans run)
      subst same_
      have perm : out.val.Perm v.val := by rw [is]; exact List.mergeSort_perm _ _
      have ordered : out.val.Pairwise fun a b => ¬key b.2.1.val < key a.2.1.val := by
        rw [is]
        refine (ParLaws.mergeSort_ordered order_.2.1 order_.2.2).imp fun h => ?_
        simpa [below] using h
      have := State.offers_sorted (le := fun a b => ¬key b < key a) s (ys := ys) (xs := library.entries.val.map entry) (fetched := out.val.map fetched)
        (fun a ha b hb h k => by
          obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
          obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
          exact indexed.apart a' ha' b' hb' (le_antisymm (not_lt.mp h) (not_lt.mp k)))
        (indexed.first e) (indexed.sorted e) (by rw [← fetches]; exact perm.map _) (List.pairwise_map.mpr ordered)
      rw [this]; rfl

/-- **`Queue::read_library`** offers the names of the library in their order. -/
theorem read_library_ok {spot} {key : Nat → List Nat} {F : Type}
    {name_ : core.ops.function.Fn F (Std.Usize × Std.Usize) (Slice Std.U8)} {f : F} {slot : Std.Usize} {library : bald_pe_library_index.LibraryIndex}
    {ys : List (Nat × Member)} (indexed : Indexed key name_ f slot library ys) {q r : Queue} {s : State}
    (h : Queue.read_library name_ q slot library f = ok r) (shows : Shows spot q s) : Shows spot r (ys.foldl State.offer s) := by
  unfold Queue.read_library at h
  obtain ⟨⟨v,sel⟩,offered,h⟩ := bind_ok.mp h
  obtain ⟨lists,fetches,places⟩ := offer_ok indexed.plain offered shows
  obtain ⟨fs,shows,is⟩ := fetch_all_ok indexed fetches places h lists
  rw [is]; exact shows
#print axioms read_library_ok

end PeQueueRust
