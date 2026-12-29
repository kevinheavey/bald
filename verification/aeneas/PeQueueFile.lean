import PeQueueSteps
import PartialLoop

/-! What Bald does with the names and libraries of a file when it reads one for `lld-link` (`Queue::parse`). -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- An iterator that gives the names `rest it`, one after the other. -/
def Gives {I : Type} (next : I → Result (Option Std.Usize × I)) (rest : I → List Nat) : Prop :=
  ∀ it o it', next it = ok (o,it') → match o with
    | none => rest it = []
    | some id => rest it = id.val :: rest it'

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem gives_slice {T : Type} (f : T → Nat) {it it' : core.slice.iter.Iter T} {o : Option T} (h : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    match o with
    | none => (it.slice.val.drop it.i).map f = []
    | some x => (it.slice.val.drop it.i).map f = f x :: (it'.slice.val.drop it'.i).map f := by
  obtain ⟨slice,none_,some_⟩ := PartialLoop.next_element _ h
  cases o with
  | none => simp [List.drop_of_length_le (none_ rfl).1]
  | some x =>
    obtain ⟨at_,step⟩ := some_ x rfl
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    dsimp only at slice step ⊢
    rw [List.drop_eq_getElem_cons lt,is,slice,step]
    rfl

/-- What is left of a copied slice. -/
def left (c : core.iter.adapters.copied.Copied (core.slice.iter.Iter Std.Usize)) : List Nat := names (c.it.slice.val.drop c.it.i)

theorem gives_copied : Gives (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
    core.marker.CopyUsize).next left := by
  intro it o it' h
  obtain ⟨⟨o1,i⟩,next,h⟩ := bind_ok.mp h
  cases same h
  have := gives_slice (·.val) next
  cases o <;> exact this

theorem gives_array : Gives (core.iter.traits.collect.IntoIteratorArray Std.Usize 1#usize).iteratorInst.next (fun it => names it.remaining) := by
  intro it o it' h
  obtain ⟨l⟩ := it
  cases l <;> cases same h <;> rfl

/-- A slice of short numbers, each made as long as the names are. -/
theorem gives_cast {F : Type} {inst : core.ops.function.FnMut F Std.U32 Std.Usize} (call : ∀ f x y, inst.call_mut f x = ok y → y.1.val = x.val) :
    Gives (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Std.U32) inst).next
      (fun m => (m.iter.slice.val.drop m.iter.i).map fun x : Std.U32 => x.val) := by
  intro it o it' h
  obtain ⟨⟨o1,i⟩,next,h⟩ := bind_ok.mp h
  have := gives_slice (·.val) next
  cases o1 with
  | none => cases same h; exact this
  | some x =>
    obtain ⟨⟨b,f⟩,ran,h⟩ := bind_ok.mp h
    cases same h
    have e := call _ _ _ ran
    dsimp only at e this ⊢
    rw [e]; exact this

theorem cast_ok (_ : Unit) (x : Std.U32) (y : Std.Usize × Unit)
    (h : (do let i ← lift (UScalar.cast .Usize x); ok (i,())) = ok y) : y.1.val = x.val := by
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  cases same h
  have := x.hBounds
  exact UScalar.cast_val_eq .Usize x |>.trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e]))))

/-- After `ids` are defined, their first bit is set, and no other bit has changed. -/
def Marked (v w : List Std.U8) (ids : List Nat) : Prop := ∀ a,
  decide (bits w a &&& 1 ≠ 0) = (decide (a ∈ ids) || decide (bits v a &&& 1 ≠ 0)) ∧
  decide (bits w a &&& 2 ≠ 0) = decide (bits v a &&& 2 ≠ 0)

theorem Marked.nil (v : List Std.U8) : Marked v v [] := fun a => by simp

theorem Marked.snoc {u v w : List Std.U8} {ids : List Nat} {id : Nat} (h : Marked u v ids) (here : bits w id = bits v id ||| 1)
    (others : ∀ a, a ≠ id → bits w a = bits v a) : Marked u w (ids ++ [id]) := by
  intro a
  obtain ⟨one,two⟩ := h a
  by_cases e : a = id
  · subst e
    rw [here,Nat.and_or_distrib_right,Nat.and_or_distrib_right,show (1 : Nat) &&& 2 = 0 from rfl,Nat.or_zero]
    refine ⟨?_,two⟩
    simp
  · rw [others a e,one,two]
    simp only [List.mem_append,List.mem_singleton,e,or_false]
    trivial

theorem definitions_ok {T0 I : Type} {inst : core.iter.traits.collect.IntoIterator T0 Std.Usize I} {rest : I → List Nat}
    (gives : Gives inst.iteratorInst.next rest) {it : I} {s t : bald_archive_extract.IdState} {u}
    (h : bald_archive_extract.IdState.add_definitions_loop inst it s = ok (.Ok u,t)) : Marked s.bits.val t.bits.val (rest it) := by
  unfold bald_archive_extract.IdState.add_definitions_loop at h
  refine PartialLoop.returns_any
    (fun x : I × bald_archive_extract.IdState => ∃ seen, rest it = seen ++ rest x.1 ∧ Marked s.bits.val x.2.bits.val seen)
    (fun r : core.result.Result Unit anyhow.Error × bald_archive_extract.IdState => ∀ u, r.1 = .Ok u → Marked s.bits.val r.2.bits.val (rest it))
    ?_ ⟨[],by simp,.nil _⟩ h u rfl
  rintro ⟨i,st⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one all sofar
  unfold bald_archive_extract.IdState.add_definitions_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives _ _ _ next
  cases o with
  | none =>
    cases same one
    intro u _
    rw [all,show rest i = [] from given,List.append_nil]
    exact sofar
  | some id =>
    obtain ⟨⟨r1,v⟩,marked,one⟩ := bind_ok.mp one
    cases r1 with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same one
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at b
      obtain ⟨_,_,b⟩ := bind_ok.mp b
      cases same b
      intro u bad; cases bad
    | Ok b1 =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      obtain ⟨here,others⟩ := mark_ok marked
      exact ⟨seen ++ [id.val],by rw [all,show rest i = id.val :: rest i' from given]; simp,sofar.snoc here others⟩
theorem Marked.trans {u v w : List Std.U8} {a b : List Nat} (h : Marked u v a) (k : Marked v w b) : Marked u w (a ++ b) := fun id => by
  rw [(k id).1,(k id).2,(h id).1,(h id).2]
  simp only [List.mem_append,Bool.decide_or]
  exact ⟨by cases decide (id ∈ a) <;> cases decide (id ∈ b) <;> simp,by trivial⟩

/-- **`Selection::define`** sets the bits of all names, and changes only what the command line defined besides. -/
theorem define_ok {I : Type} {inst : core.iter.traits.iterator.Iterator I Std.Usize} {rest : I → List Nat} (gives : Gives inst.next rest) {line : Bool}
    {it : I} {s t : Selection} {u} (h : Selection.define line inst s it = ok (.Ok u,t)) :
    ∃ state who, t = {s with state, by_command_line := who} ∧ Marked s.state.bits.val state.bits.val (rest it) := by
  unfold Selection.define Selection.define_loop at h
  refine PartialLoop.returns_any
    (fun x : I × Selection => ∃ seen, rest it = seen ++ rest x.1 ∧ ∃ state who, x.2 = {s with state, by_command_line := who} ∧
      Marked s.state.bits.val state.bits.val seen)
    (fun r : core.result.Result Unit anyhow.Error × Selection => ∀ u, r.1 = .Ok u → ∃ state who, r.2 = {s with state, by_command_line := who} ∧
      Marked s.state.bits.val state.bits.val (rest it))
    ?_ ⟨[],by simp,_,_,rfl,.nil _⟩ h u rfl
  rintro ⟨i,s'⟩ out ⟨seen,all,state,who,rfl,sofar⟩ one
  dsimp only at one all
  unfold Selection.define_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives _ _ _ next
  cases o with
  | none =>
    cases same one
    intro u _
    exact ⟨_,_,rfl,by rw [all,show rest i = [] from given,List.append_nil]; exact sofar⟩
  | some id =>
    obtain ⟨⟨s1,i1⟩,noted,one⟩ := bind_ok.mp one
    have : i1 = i' ∧ ∃ who, s1 = {s with state, by_command_line := who} := by
      cases line with
      | false => cases same noted; exact ⟨rfl,_,rfl⟩
      | true =>
        obtain ⟨_,_,noted⟩ := bind_ok.mp noted
        obtain ⟨_,_,noted⟩ := bind_ok.mp noted
        cases same noted; exact ⟨rfl,_,rfl⟩
    obtain ⟨rfl,who',rfl⟩ := this
    obtain ⟨⟨r1,is⟩,added,one⟩ := bind_ok.mp one
    unfold bald_archive_extract.IdState.add_definitions at added
    obtain ⟨_,start,added⟩ := bind_ok.mp added
    cases same start
    cases r1 with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same one
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at b
      obtain ⟨_,_,b⟩ := bind_ok.mp b
      cases same b
      intro u bad; cases bad
    | Ok u1 =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      refine ⟨seen ++ [id.val],by rw [all,show rest i = id.val :: rest i1 from given]; simp,_,_,rfl,?_⟩
      exact sofar.trans (definitions_ok gives_array added)

/-- **`Queue::references`** notes each reference in turn. -/
theorem references_ok (wide : System.Platform.numBits = 64) {spot} {I : Type} {inst : core.iter.traits.iterator.Iterator I Std.Usize} {rest : I → List Nat}
    (gives : Gives inst.next rest) {it : I} {q r : Queue} {s : PeQueue.State} {u}
    (h : Queue.references inst q it = ok (.Ok u,r)) (shows : Shows spot q s) : Shows spot r ((rest it).foldl PeQueue.State.refer s) := by
  unfold Queue.references Queue.references_loop at h
  refine PartialLoop.returns_any
    (fun x : I × Queue => ∃ seen, rest it = seen ++ rest x.1 ∧ Shows spot x.2 (seen.foldl PeQueue.State.refer s))
    (fun t : core.result.Result Unit anyhow.Error × Queue => ∀ u, t.1 = .Ok u → Shows spot t.2 ((rest it).foldl PeQueue.State.refer s))
    ?_ ⟨[],by simp,shows⟩ h u rfl
  rintro ⟨i,q'⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one sofar all
  unfold Queue.references_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives _ _ _ next
  cases o with
  | none =>
    cases same one
    intro u _
    rw [all,show rest i = [] from given,List.append_nil]
    exact sofar
  | some id =>
    obtain ⟨⟨r1,q1⟩,ran,one⟩ := bind_ok.mp one
    cases r1 with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same one
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at b
      obtain ⟨_,_,b⟩ := bind_ok.mp b
      cases same b
      intro u bad; cases bad
    | Ok u1 =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      cases same one
      refine ⟨seen ++ [id.val],by rw [all,show rest i = id.val :: rest i' from given]; simp,?_⟩
      rw [List.foldl_append]
      exact reference_ok wide ran sofar

theorem usize_eq (a b : Std.Usize) : decide (a = b) = decide (a.val = b.val) := decide_eq_decide.mpr (UScalar.eq_equiv a b)

theorem insert_ok {s t : std.collections.hash.set.HashSet Std.Usize} {x : Std.Usize} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert core.cmp.EqUsize s x = ok (b,t)) :
    b = !decide (x ∈ s.keys) ∧ ∀ y, decide (y ∈ t.keys) = (decide (y = x) || decide (y ∈ s.keys)) := by
  rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => rfl] at h
  cases same h
  refine ⟨by simp,fun y => ?_⟩
  by_cases e : x ∈ s.keys
  · by_cases f : y = x
    · subst f; simp [e]
    · simp [e,f]
  · simp [e]

/-- **`Queue::queue_library`** is `State.ask`. -/
theorem queue_library_ok {spot} {q r : Queue} {s : PeQueue.State} {l : Std.Usize} (h : Queue.queue_library q l = ok r) (shows : Shows spot q s) :
    Shows spot r (s.ask l.val) := by
  unfold Queue.queue_library at h
  obtain ⟨⟨b,hs⟩,ins,h⟩ := bind_ok.mp h
  obtain ⟨new,keys⟩ := insert_ok ins
  unfold PeQueue.State.ask
  rw [shows.read]
  cases b with
  | true =>
    obtain ⟨_,push,h⟩ := bind_ok.mp h
    cases same push
    cases same h
    have no : decide (l ∈ q.selection.read.keys) = false := by simpa using new.symm
    rw [no,ite_eq_right Bool.false_ne_true]
    refine ⟨shows.defined,shows.needed,shows.provider,shows.settled,push_ (shows.queue) (.library l),fun a => ?_,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    dsimp only at keys ⊢
    rw [keys,← shows.read]
    simp only [PeQueue.mark,Bool.or_assoc,usize_eq]
  | false =>
    cases same h
    have yes : decide (l ∈ q.selection.read.keys) = true := by simpa using new.symm
    rw [yes,ite_eq_left rfl]
    refine ⟨shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,fun a => ?_,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    dsimp only
    rw [keys,shows.read]
    by_cases e : a = l
    · subst e; simp [yes]
    · simp [e]

theorem queue_libraries_ok {spot} {q r : Queue} {s : PeQueue.State} {l : Slice Std.Usize} (h : Queue.queue_libraries q l = ok r) (shows : Shows spot q s) :
    Shows spot r ((names l.val).foldl PeQueue.State.ask s) := by
  unfold Queue.queue_libraries at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  obtain ⟨⟨vd,sel,n1,n2⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold Queue.queue_libraries_loop at ran
  have start : it = ⟨l,0⟩ := (same start).symm
  subst start
  refine PartialLoop.returns_any
    (fun x : core.slice.iter.Iter Std.Usize × List Task × Selection × Std.Usize × Std.Usize =>
      ∃ seen, names l.val = seen ++ names (x.1.slice.val.drop x.1.i) ∧ Shows spot ⟨x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩ (seen.foldl PeQueue.State.ask s))
    (fun x : List Task × Selection × Std.Usize × Std.Usize => Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ ((names l.val).foldl PeQueue.State.ask s))
    ?_ ⟨[],by simp,shows⟩ ran
  rintro ⟨i,vd,sel,n1,n2⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one sofar all
  unfold Queue.queue_libraries_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives_slice (·.val) next
  cases o with
  | none =>
    cases same one
    dsimp only
    rw [all,show names (i.slice.val.drop i.i) = [] from given,List.append_nil]
    exact sofar
  | some id =>
    obtain ⟨q1,ran,one⟩ := bind_ok.mp one
    cases same one
    refine ⟨seen ++ [id.val],by rw [all,show names (i.slice.val.drop i.i) = id.val :: names (i'.slice.val.drop i'.i) from given]; simp,?_⟩
    rw [List.foldl_append]
    exact queue_library_ok ran sofar

/-- A set stays as it is if nothing comes. -/
theorem extend_none {T S B I : Type} {eq : core.cmp.Eq T} {hash : core.hash.Hash T} {build : core.hash.BuildHasher S B}
    {it : core.iter.traits.iterator.Iterator I T} {i : I} {s t : std.collections.hash.set.HashSet T}
    (none_ : ∀ o i', it.next i = ok (o,i') → o = none)
    (h : std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend eq hash build (core.iter.traits.collect.IntoIterator.Blanket it) s i = ok t) :
    t = s := by
  unfold std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  refine PartialLoop.returns_any (fun x : I × std.collections.hash.set.HashSet T => x = (i,s)) (fun x => x = s) ?_ rfl h
  rintro _ out rfl one
  dsimp only at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  cases none_ _ _ next
  cases same one
  rfl

/-- **`Selection::note_anti_dependencies`** changes nothing that decides about loading, and nothing at all for an ordinary file. -/
theorem note_ok {s t : Selection} {p : bald_pe_extract_steps.Parsed} {w : Slice Std.Usize} (h : Selection.note_anti_dependencies s p w = ok t)
    (plain : p.anti_dependencies.val = []) (none_ : s.anti_dependencies.keys = []) :
    ∃ anti, t = {s with anti_dependencies := anti} ∧ anti.keys = [] := by
  unfold Selection.note_anti_dependencies at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨hs,more,h⟩ := bind_ok.mp h
  have : hs = s.anti_dependencies := extend_none (fun o i' next => by
    have empty : (alloc.vec.Vec.deref p.anti_dependencies).val = [] := by rw [deref_val]; exact plain
    have run := ((core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref p.anti_dependencies) 0).copied core.marker.CopyUsize).filter
      Selection.note_anti_dependencies.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool s.state (fun _ => true) (by simp [empty])
    rw [empty,List.drop_nil,List.filter_nil] at run
    cases run with
    | nil stop => cases same (stop.symm.trans next); rfl) more
  subst this
  obtain ⟨b,empty,h⟩ := bind_ok.mp h
  have : b = true := by rw [← same empty,none_]; rfl
  subst this
  cases same h
  exact ⟨_,rfl,none_⟩

/-- What a set has after a slice went in. -/
theorem extend_ok {s t : std.collections.hash.set.HashSet Std.Usize} {l : Slice Std.Usize} {S B : Type} {hash : core.hash.Hash Std.Usize}
    {build : core.hash.BuildHasher S B}
    (h : std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend core.cmp.EqUsize hash build
      (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
        core.marker.CopyUsize)) s ⟨⟨l,0⟩⟩ = ok t) (y : Std.Usize) : decide (y ∈ t.keys) = (decide (y.val ∈ names l.val) || decide (y ∈ s.keys)) := by
  unfold std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  refine PartialLoop.returns_any
    (fun x : core.iter.adapters.copied.Copied (core.slice.iter.Iter Std.Usize) × std.collections.hash.set.HashSet Std.Usize =>
      ∃ seen, names l.val = seen ++ left x.1 ∧ decide (y ∈ x.2.keys) = (decide (y.val ∈ seen) || decide (y ∈ s.keys)))
    (fun x => decide (y ∈ x.keys) = (decide (y.val ∈ names l.val) || decide (y ∈ s.keys)))
    ?_ ⟨[],by simp [left],by simp⟩ h
  rintro ⟨i,s'⟩ out ⟨seen,all,sofar⟩ one
  dsimp only at one sofar all
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  have given := gives_copied _ _ _ next
  cases o with
  | none =>
    cases same one
    dsimp only
    rw [all,show left i = [] from given,List.append_nil]
    exact sofar
  | some id =>
    obtain ⟨⟨b,s1⟩,ran,one⟩ := bind_ok.mp one
    cases same one
    refine ⟨seen ++ [id.val],by rw [all,show left i = id.val :: left i' from given]; simp,?_⟩
    dsimp only
    rw [(insert_ok ran).2,sofar]
    rw [usize_eq]
    simp only [List.mem_append,List.mem_singleton,Bool.decide_or]
    cases decide (y.val = id.val) <;> simp

theorem declare_no {u : PeQueue.State} {p : Nat × Nat} (h : (u.declared.any (·.1 = p.1)) = true) : u.declare p = u := by
  unfold PeQueue.State.declare; rw [h]; rfl

theorem declare_new {u : PeQueue.State} {p : Nat × Nat} (h : (u.declared.any (·.1 = p.1)) = false) : (u.declare p).declared = u.declared ++ [p] := by
  unfold PeQueue.State.declare; rw [h]; rfl

/-- **`Selection::declare`** notes the first fallback of each name. -/
theorem declare_ok {s t : Selection} {l : Slice (Slice Std.U8 × (Std.Usize × Std.Usize))} {key : Nat → List Nat} {known : List (Nat × Nat)}
    (h : Selection.declare s l = ok t) (spelt : ∀ x ∈ l.val, x.1.val.map (·.val) = key x.2.1.val)
    (noted : Noted key s.declared.val s.declares.keys s.exports.val known) : ∃ declared declares, t = {s with declared, declares} ∧
      ∀ u : PeQueue.State, u.declared = known → Noted key declared.val declares.keys s.exports.val ((pairs l.val).foldl PeQueue.State.declare u).declared := by
  unfold Selection.declare at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  have start : it = ⟨l,0⟩ := (same start).symm
  subst start
  unfold Selection.declare_loop at h
  refine PartialLoop.returns_any
    (fun x : core.slice.iter.Iter (Slice Std.U8 × (Std.Usize × Std.Usize)) × Selection => ∃ seen, l.val = seen ++ x.1.slice.val.drop x.1.i ∧
      ∃ declared declares, x.2 = {s with declared, declares} ∧
        ∀ u : PeQueue.State, u.declared = known → Noted key declared.val declares.keys s.exports.val ((pairs seen).foldl PeQueue.State.declare u).declared)
    (fun x : Selection => ∃ declared declares, x = {s with declared, declares} ∧
      ∀ u : PeQueue.State, u.declared = known → Noted key declared.val declares.keys s.exports.val ((pairs l.val).foldl PeQueue.State.declare u).declared)
    ?_ ⟨[],by simp,_,_,rfl,fun u e => by rw [show (pairs []).foldl PeQueue.State.declare u = u from rfl,e]; exact noted⟩ h
  rintro ⟨i,s'⟩ out ⟨seen,all,a,b,rfl,now⟩ one
  dsimp only at one all
  unfold Selection.declare_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice,no,yes⟩ := PartialLoop.next_element _ next
  cases o with
  | none =>
    cases same one
    refine ⟨_,_,rfl,?_⟩
    rw [all,List.drop_of_length_le (no rfl).1,List.append_nil]; exact now
  | some x =>
    obtain ⟨at_,step⟩ := yes x rfl
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp at_
    have cut : l.val = (seen ++ [x]) ++ i'.slice.val.drop i'.i := by
      rw [all,List.drop_eq_getElem_cons lt,at_]
      dsimp only at slice step
      rw [slice,step]; simp
    obtain ⟨nm,f,t⟩ := x
    have sp : nm.val.map (·.val) = key f.val := spelt (nm,f,t) (by rw [cut]; simp)
    obtain ⟨⟨new,hs⟩,ins,one⟩ := bind_ok.mp one
    obtain ⟨fresh,keys⟩ := insert_ok ins
    have grown : ∀ u : PeQueue.State, ((pairs (seen ++ [(nm,f,t)])).foldl PeQueue.State.declare u) =
        ((pairs seen).foldl PeQueue.State.declare u).declare (f.val,t.val) := fun u => by simp [pairs]
    cases new with
    | true =>
      obtain ⟨c,clone,one⟩ := bind_ok.mp one
      obtain ⟨v,push,one⟩ := bind_ok.mp one
      cases same one
      have push := PartialLoop.pushed _ push
      have clone : c = (nm,f,t) := by
        unfold core.clone.CloneTuple3.clone at clone
        obtain ⟨_,e,clone⟩ := bind_ok.mp clone
        cases same e
        obtain ⟨_,e,clone⟩ := bind_ok.mp clone
        cases same e
        obtain ⟨_,e,clone⟩ := bind_ok.mp clone
        cases same e
        exact (same clone).symm
      refine ⟨_,cut,_,_,rfl,fun u e => ?_⟩
      have n := now u e
      have no : (((pairs seen).foldl PeQueue.State.declare u).declared.any (·.1 = f.val)) = false := by
        rw [n.first f]; simpa using fresh.symm
      rw [grown,declare_new no]
      refine ⟨by rw [push,n.same,clone]; simp [pairs],fun id => ?_,fun y m => ?_,n.exports⟩
      · rw [keys,← n.first id,List.any_append]
        simp only [List.any_cons,List.any_nil,Bool.or_false,usize_eq,eq_comm (a := f.val)]
        exact Bool.or_comm ..
      · rw [push] at m
        rcases List.mem_append.mp m with m | m
        · exact n.spelt y m
        · cases List.mem_singleton.mp m; rw [clone]; exact sp
    | false =>
      cases same one
      refine ⟨_,cut,_,_,rfl,fun u e => ?_⟩
      have n := now u e
      have yes : (((pairs seen).foldl PeQueue.State.declare u).declared.any (·.1 = f.val)) = true := by
        rw [n.first f]; simpa using fresh.symm
      rw [grown,declare_no yes]
      refine ⟨n.same,fun id => ?_,n.spelt,n.exports⟩
      rw [keys,n.first id]
      by_cases e : id = f
      · subst e; rw [← n.first id,yes]; simp
      · simp [e]

/-- **`Queue::add_directives`** asks for libraries and then bans some. -/
theorem directives_ok {spot} {q r : Queue} {s : PeQueue.State} {p : bald_pe_extract_steps.Parsed} (h : Queue.add_directives q p = ok r)
    (spelt : ∀ x ∈ p.alternates.val, x.1.val.map (·.val) = spot.key x.2.1.val) (shows : Shows spot q s) :
    Shows spot r ((pairs p.alternates.val).foldl PeQueue.State.declare <|
      (names p.suppresses.val).foldl PeQueue.State.ban ((names p.libraries.val).foldl PeQueue.State.ask s)) := by
  unfold Queue.add_directives at h
  obtain ⟨q1,libraries,h⟩ := bind_ok.mp h
  have asked : Shows spot q1 ((names p.libraries.val).foldl PeQueue.State.ask s) := by
    rw [← deref_val]; exact queue_libraries_ok libraries shows
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨hs,more,h⟩ := bind_ok.mp h
  have more := extend_ok more
  rw [deref_val] at more
  obtain ⟨s3,declared,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨_,_,rfl,noted⟩ := declare_ok declared (by rw [deref_val]; exact spelt) asked.noted
  rw [deref_val] at noted
  rw [PeQueue.declares_eq,PeQueue.bans_eq]
  refine ⟨asked.defined,asked.needed,asked.provider,asked.settled,asked.queue,fun l => ?_,asked.sound,asked.plain,asked.pulled,asked.order,asked.anti,noted _ rfl⟩
  dsimp only
  rw [more,← asked.read]
  show (_ || (decide (l.val ∈ names p.suppresses.val) || _)) = (decide (l.val ∈ names p.suppresses.val) || _)
  generalize decide (l.val ∈ names p.suppresses.val) = a
  cases a <;> simp

/-- Once the bits are set, all these names are defined. -/
theorem Shows.marked {spot} {q r : Queue} {s : PeQueue.State} {ids : List Nat} (shows : Shows spot q s)
    (marked : Marked q.selection.state.bits.val r.selection.state.bits.val ids) (tasks : r.tasks = q.tasks) (offers_ : r.selection.lazy = q.selection.lazy)
    (read : r.selection.read = q.selection.read) (plain : r.selection.ec_functions = q.selection.ec_functions)
    (pulled : r.selection.pulled = q.selection.pulled) (order : r.selection.order = q.selection.order)
    (anti : r.selection.anti_dependencies.keys = [])
    (noted : Noted spot.key r.selection.declared.val r.selection.declares.keys r.selection.exports.val s.declared) :
    Shows spot r (ids.foldl PeQueue.State.define s) := by
  rw [PeQueue.defines_eq]
  exact ⟨fun id => by rw [(marked id).1,← shows.defined],fun id => by rw [(marked id).2]; exact shows.needed id,
    fun id => by rw [offers_]; exact shows.provider id,fun id => by rw [offers_]; exact shows.settled id,by rw [tasks]; exact shows.queue,
    fun l => by rw [read]; exact shows.read l,by rw [offers_]; exact shows.sound,fun id o => by rw [plain]; exact shows.plain id o,
    by rw [pulled]; exact shows.pulled,by rw [order]; exact shows.order,anti,noted⟩

theorem failed {α : Type} {e : anyhow.Error} {x y : α} {u : Unit} (h : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) (.Err e)
      ok (r,x)) = ok (core.result.Result.Ok u,y)) : False := by
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same h
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at b
  obtain ⟨_,_,b⟩ := bind_ok.mp b
  cases same b

theorem weak_ok {p : bald_pe_extract_types.ArchiveSymbols} {w : Slice Std.Usize} (h : bald_pe_extract_steps.weak_ids p = ok w) :
    names w.val = (p.weak_ids.value.map fun v => names v.val).getD [] := by
  unfold bald_pe_extract_steps.weak_ids at h
  obtain ⟨o,got,h⟩ := bind_ok.mp h
  cases same got
  obtain ⟨_,empty,h⟩ := bind_ok.mp h
  cases same empty
  cases e : p.weak_ids.value with
  | none => rw [e] at h; cases same h; rfl
  | some v => rw [e] at h; cases same h; simp [deref_val]

/-- **`Queue::parse` is `State.take`.** -/
theorem parse_ok (wide : System.Platform.numBits = 64) {spot} {line : Bool} {q r : Queue} {s : PeQueue.State} {p : bald_pe_extract_steps.Parsed}
    (plain : p.anti_dependencies.val = []) (spelt : ∀ x ∈ p.alternates.val, x.1.val.map (·.val) = spot.key x.2.1.val)
    {fresh : Option bald_pe_extract_fresh.Fresh} {u} (h : Queue.parse line q p fresh = ok (.Ok u,r)) (shows : Shows spot q s) :
    Shows spot r (s.take (readsOf p fresh)) := by
  -- What is the same for both kinds of names.
  have both : ∀ {I : Type} {one two : core.iter.traits.iterator.Iterator I Std.Usize} {rest : I → List Nat}, Gives one.next rest → Gives two.next rest →
      ∀ {a b : I} {w : Slice Std.Usize} {s0 s1 : Selection} {st : bald_archive_extract.IdState} {q1 q2 : Queue} {u1 u2 u3},
        Selection.note_anti_dependencies q.selection p w = ok s0 → Selection.define line one s0 a = ok (.Ok u1,s1) →
        bald_archive_extract.IdState.add_definitions (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorCopied
          (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.marker.CopyUsize)) s1.state ⟨⟨w,0⟩⟩ = ok (.Ok u2,st) →
        Queue.references two {q with selection := {s1 with state := st}} b = ok (.Ok u3,q1) → Queue.add_directives q1 p = ok q2 →
          Shows spot q2 (s.take ⟨rest a ++ names w.val,rest b,names p.libraries.val,names p.suppresses.val,pairs p.alternates.val⟩) := by
    intro I one two rest g1 g2 a b w s0 s1 st q1 q2 u1 u2 u3 noted defined weak refs dirs
    obtain ⟨_,rfl,anti⟩ := note_ok noted plain shows.anti
    obtain ⟨_,_,rfl,first⟩ := define_ok g1 defined
    unfold bald_archive_extract.IdState.add_definitions at weak
    obtain ⟨_,start,weak⟩ := bind_ok.mp weak
    cases same start
    have all := first.trans (definitions_ok gives_copied weak)
    have := references_ok wide g2 refs (shows.marked all rfl rfl rfl rfl rfl rfl anti shows.noted)
    exact directives_ok dirs spelt this
  unfold Queue.parse at h
  obtain ⟨_,same_,h⟩ := bind_ok.mp h
  cases same same_
  obtain ⟨w,weak,h⟩ := bind_ok.mp h
  obtain ⟨s0,noted,h⟩ := bind_ok.mp h
  have weak := weak_ok weak
  unfold readsOf
  dsimp only
  rw [← weak]
  cases fresh with
  | none =>
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨r1,s1⟩,defined,h⟩ := bind_ok.mp h
    cases r1 with
    | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
    | Ok _ =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨r2,st⟩,added,h⟩ := bind_ok.mp h
    cases r2 with
    | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
    | Ok _ =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨r3,q1⟩,refs,h⟩ := bind_ok.mp h
    cases r3 with
    | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
    | Ok _ =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨q2,dirs,h⟩ := bind_ok.mp h
    cases same h
    have := both gives_copied gives_copied noted defined added refs dirs
    simpa only [left,List.drop_zero,deref_val] using this
  | some f =>
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨r1,s1⟩,defined,h⟩ := bind_ok.mp h
    cases r1 with
    | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
    | Ok _ =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨r2,st⟩,added,h⟩ := bind_ok.mp h
    cases r2 with
    | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
    | Ok _ =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    obtain ⟨⟨r3,q1⟩,refs,h⟩ := bind_ok.mp h
    cases r3 with
    | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
    | Ok _ =>
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨q2,dirs,h⟩ := bind_ok.mp h
    cases same h
    have := both (gives_cast cast_ok) (gives_cast cast_ok) noted defined added refs dirs
    simpa only [List.drop_zero,deref_val] using this
#print axioms parse_ok

end PeQueueRust
