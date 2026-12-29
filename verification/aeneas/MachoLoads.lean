import MachoLoadNames

/-! Bald loads archive members in the order of `World.loads`. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open CoreLink (Pool)
namespace MachoLoads
open MachoLoading (World Task mark asks_start go_step)
open MachoLoadNames
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {D F L I : Type} {many : core.iter.traits.collect.IntoIterator D Std.Usize I} {call : core.ops.function.Fn F Std.Usize D}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}
  {w : World} {names members : Nat} {s : MachoLoading.State} {left : Pool Task} {n : Names}

theorem define_loop_is {v : alloc.vec.Vec Bool} {f : Nat → Bool} {it : I} {ids : List Std.Usize} (read : Reads many.iteratorInst.next it ids) :
    Flags v names f → (∀ id ∈ ids, id.val < names) → ∃ v', Names.define_loop many it v = ok v' ∧
      Flags v' names (fun i => decide (i ∈ ids.map (·.val)) || f i) := by
  induction read generalizing v f with
  | nil stop => exact fun h _ => ⟨v,LoopRounds.last (by simp only [Names.define_loop.body,stop,lift,bind_ok,bind_tc_ok]; rfl),h.same fun i _ => by simp⟩
  | @cons i j x xs step _ ih =>
    intro h small
    obtain ⟨y,run,h'⟩ := h.put (small x (by simp))
    obtain ⟨v',go,fl⟩ := ih h' fun id m => small id (by simp [m])
    refine ⟨v',(LoopRounds.more ?_).trans go,fl.same fun i _ => ?_⟩
    · simp only [Names.define_loop.body,step,run,lift,bind_ok,bind_tc_ok,uncurry]
    · by_cases a : i = x.val <;> by_cases b : i ∈ xs.map (·.val) <;> simp_all [mark]

/-- What Bald gives to `extract`, for the world `w`. -/
structure Given (many : core.iter.traits.collect.IntoIterator D Std.Usize I) (call : core.ops.function.Fn F Std.Usize D)
    (tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit) (w : World) (names members : Nat) (refs : Slice (alloc.vec.Vec Std.Usize)) (f : F) : Prop where
  size : refs.val.length = members
  refers : ∀ m v, refs.val[m]? = some v → v.val.map (·.val) = w.refers m ∧ ∀ id ∈ v.val, id.val < names
  defines : ∀ m : Std.Usize, m.val < members → ∃ t it ids, call.call f m = ok t ∧ many.into_iter t = ok it ∧ Reads many.iteratorInst.next it ids ∧
    ids.map (·.val) = w.defines m.val ∧ ∀ id ∈ ids, id.val < names
  tells : ∀ l a, ∃ l', tell.call_mut l a = ok ((),l')

/-- What is left to do for a loaded member. -/
def rest (w : World) (x : Selected × Std.Usize) : List Task := ((w.refers x.1.member.val).drop x.2.val).map .refer ++ [.finish x.1.member.val]

/-- What is left to do for all of them, innermost first. -/
def todo (w : World) (stack : List (Selected × Std.Usize)) : List Task := stack.reverse.flatMap (rest w)

/-- `k` is where the walk is. `soon` are members that Bald loads next. -/
structure Fits (w : World) (names members : Nat) (refs : Slice (alloc.vec.Vec Std.Usize)) (f : F) (soon : List Nat) (s : MachoLoading.State)
    (left : Pool Task) (k : Walk F L) : Prop where
  refs : k.undefined = refs
  given : k.defined = f
  holds : Holds w names members s left k.names
  read : k.read.val = s.loaded.length
  placed : k.ordered.val.map (·.member.val) = s.placed
  /-- `read` is the member's place in the order of loading. -/
  reads : ∀ x ∈ k.ordered.val ++ k.stack.val.map (·.1), s.loaded[x.read.val]? = some x.member.val
  stack : ∀ x ∈ k.stack.val, x.1.member.val < members ∧ x.2.val ≤ (w.refers x.1.member.val).length
  count : s.loaded.length = s.placed.length + k.stack.val.length
  once : s.loaded.Nodup
  gone : ∀ m ∈ s.loaded, m < members ∧ left.work? m = none ∧ m ∉ soon
  soon : ∀ m ∈ soon, left.work? m = none

theorem Fits.few {refs f soon} {k : Walk F L} (h : Fits w names members refs f soon s left k) {m : Nat} (lt : m < members) (new : m ∉ s.loaded) :
    s.loaded.length < members := by
  have : (m :: s.loaded).length ≤ (List.range members).length := by
    refine List.Subperm.length_le (List.subperm_of_subset (List.nodup_cons.mpr ⟨new,h.once⟩) fun x hx => ?_)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_range.mpr lt
    · exact List.mem_range.mpr (h.gone x hx).1
  simpa using this

theorem load_is {refs f soon} {k : Walk F L} (g : Given many call tell w names members refs f) (h : Fits w names members refs f soon s left k)
    {m : Std.Usize} (why : Option Std.Usize) (lt : m.val < members) (gone : left.work? m.val = none) (new : m.val ∉ s.loaded) (now : m.val ∉ soon) :
    ∃ k', Walk.load many call tell k m why = ok k' ∧ k'.names.pending = k.names.pending ∧
      todo w k'.stack.val = (w.refers m.val).map .refer ++ [.finish m.val] ++ todo w k.stack.val ∧
      Fits w names members refs f soon (w.step s (.start m.val)).1 left k' := by
  obtain ⟨l',told⟩ := g.tells k.loaded (m,why)
  obtain ⟨t,it,ids,given,into,read,are,small⟩ := g.defines m lt
  obtain ⟨v',go,flags⟩ := define_loop_is (many := many) read h.holds.defined small
  have few := h.few lt new
  have cap : members ≤ Std.Usize.max := by rw [← g.size]; exact refs.property
  obtain ⟨st,push,stv⟩ := Straight.result (alloc.vec.Vec.push_spec k.stack (({ member := m, read := k.read } : Selected),0#usize) (by have := h.count; omega))
  obtain ⟨r',run,run',rv⟩ := Straight.plusSize k.read 1#usize (by have := h.read; scalar_tac)
  have rv : r'.val = k.read.val+1 := rv
  refine ⟨{ k with loaded := l', names := { k.names with defined := v' }, stack := st, read := r' },?_,rfl,?_,?_⟩
  · simp only [Walk.load,told,h.given,given,Names.define,into,go,push,run,run',lift,bind_ok,bind_tc_ok]
    rfl
  · simp only [stv,todo,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.flatMap_cons,rest]
    rfl
  · refine ⟨h.refs,h.given,⟨h.holds.count,h.holds.definers,h.holds.able,?_,h.holds.pulled,h.holds.work,h.holds.room⟩,?_,h.placed,?_,?_,?_,?_,?_,h.soon⟩
    · exact flags.same fun i _ => by simp only [World.step,are]
    · simp [World.step,rv,h.read]
    · intro x hx
      simp only [stv,List.map_append,← List.append_assoc,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hx
      simp only [World.step]
      rcases hx with hx | rfl
      · have := h.reads x (List.mem_append.mpr hx)
        have lt := (List.getElem?_eq_some_iff.mp this).1
        rw [List.getElem?_append_left lt]; exact this
      · simp [h.read]
    · intro x hx
      simp only [stv,List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.stack x hx
      · exact ⟨lt,Nat.zero_le _⟩
    · simp only [World.step,stv,List.length_append,List.length_singleton,h.count]; omega
    · exact List.nodup_append.mpr ⟨h.once,by simp,by simp; exact fun a ha e => new (e ▸ ha)⟩
    · intro x hx
      simp only [World.step,List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.gone x hx
      · exact ⟨lt,gone,now⟩

theorem _root_.MachoLoadNames.Waiting.started {v : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) (m : Nat) :
    Waiting w names (w.step s (.start m)).1 left v r :=
  ⟨h.1,fun i lt le want => (h.2 i lt le want).imp_right fun d a ha => d a (asks_start m i a ha)⟩

theorem _root_.MachoLoadNames.Waiting.finished {v : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) (m : Nat) :
    Waiting w names (w.step s (.finish m)).1 left v r := h

/-- A name that is registered already is settled by its own request. -/
theorem _root_.MachoLoadNames.Waiting.referred {v : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) (i : Nat) :
    Waiting w names (w.step s (.refer i)).1 (left.take (w.asks s i)).1 v r := by
  refine ⟨fun j on => ?_,fun j lt le want => ?_⟩
  · obtain ⟨a,b,c⟩ := h.1 j on
    exact ⟨a,b,by simp [World.step,mark,c]⟩
  · by_cases e : j = i
    · subst e; exact .inr (settled_self (w := w) (s := s) (left := left) j)
    · exact (h.2 j lt le (by simpa [World.step,mark,e] using want)).imp_right fun d => d.taken

theorem _root_.MachoLoadNames.Waiting.waited {v v' : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) {i : Nat} (lt : i < names) (le : r ≤ i)
    (now : ∀ j, waits v' j = (decide (j = i) || waits v j)) : Waiting w names (w.step s (.refer i)).1 left v' r := by
  refine ⟨fun j on => ?_,fun j lj lej want => ?_⟩
  · rw [now,Bool.or_eq_true,decide_eq_true_eq] at on
    rcases on with rfl | on
    · exact ⟨lt,le,by simp [World.step,mark]⟩
    · obtain ⟨a,b,c⟩ := h.1 j on
      exact ⟨a,b,by simp [World.step,mark,c]⟩
  · by_cases e : j = i
    · exact .inl (by rw [now]; simp [e])
    · refine (h.2 j lj lej (by simpa [World.step,mark,e] using want)).imp_left fun on => ?_
      rw [now,on,Bool.or_true]

/-- The same after a change of the names and the innermost place. -/
theorem Fits.next {refs f soon} {k : Walk F L} (h : Fits w names members refs f soon s left k) {t : MachoLoading.State} {left' : Pool Task}
    {n : Names} {st : alloc.vec.Vec (Selected × Std.Usize)} {before : List (Selected × Std.Usize)} {x y : Selected × Std.Usize}
    (loaded : t.loaded = s.loaded) (placed : t.placed = s.placed) (hold : Holds w names members t left' n)
    (less : ∀ m, left.work? m = none → left'.work? m = none) (is : k.stack.val = before ++ [x]) (is' : st.val = before ++ [y]) (same : y.1 = x.1)
    (fine : y.2.val ≤ (w.refers y.1.member.val).length) :
    Fits w names members refs f soon t left' { k with names := n, stack := st } := by
  refine ⟨h.refs,h.given,hold,by rw [loaded]; exact h.read,by rw [placed]; exact h.placed,fun z hz => ?_,fun z hz => ?_,?_,by rw [loaded]; exact h.once,?_,fun m hm => less m (h.soon m hm)⟩
  · rw [loaded]; refine h.reads z ?_
    simpa [is,is',same] using hz
  · simp only [is',List.mem_append,List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact h.stack z (by rw [is]; simp [hz])
    · exact ⟨by rw [same]; exact (h.stack x (by rw [is]; simp)).1,fine⟩
  · rw [loaded,placed,h.count,is,is']; simp
  · rw [loaded]; exact fun m hm => ⟨(h.gone m hm).1,less m (h.gone m hm).2.1,(h.gone m hm).2.2⟩

/-- `follow` as a walk that starts and ends with the same kind of state. -/
def loops (many : core.iter.traits.collect.IntoIterator D Std.Usize I) (call : core.ops.function.Fn F Std.Usize D)
    (tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit) (k : Walk F L) (top : Std.Usize) :=
  Walk.follow_loop many call tell k.undefined k.defined k.loaded k.names k.stack k.read k.ordered top

/-- One round of `follow`, with the stack as a list. `plus` is the sum with or without an overflow check. -/
theorem round (k : Walk F L) (top : Std.Usize) {before : List (Selected × Std.Usize)} {x : Selected × Std.Usize} (is : k.stack.val = before ++ [x]) :
    ∃ plus : Result Std.Usize, (∀ next, x.2 + 1#usize = ok next → Std.Usize.wrapping_add x.2 1#usize = next → plus = ok next) ∧
    Walk.follow_loop.body many call tell top k.undefined k.defined k.loaded k.names k.stack k.read k.ordered = (do
      let references ← Slice.index_usize k.undefined x.1.member
      if x.2 = alloc.vec.Vec.len references then do
        let done_ ← alloc.vec.Vec.push k.ordered x.1
        ok (.cont (k.undefined,k.defined,k.loaded,k.names,.from before (by have := k.stack.property; rw [is] at this; simp at this; omega),k.read,done_))
      else do
        let id ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) references x.2
        let next ← plus
        let (o,n) ← Names.refer k.names id top
        let st : alloc.vec.Vec (Selected × Std.Usize) := .from (before ++ [(x.1,next)]) (by have := k.stack.property; rw [is] at this; simpa using this)
        match o with
        | none => ok (.cont (k.undefined,k.defined,k.loaded,n,st,k.read,k.ordered))
        | some member => do
          let k' ← Walk.load many call tell { k with names := n, stack := st } member (some id)
          ok (.cont (k'.undefined,k'.defined,k'.loaded,k'.names,k'.stack,k'.read,k'.ordered))) := by
  have last : k.stack.slice.val.getLast? = some x := by change k.stack.val.getLast? = _; rw [is]; simp
  have put (y : Selected × Std.Usize) (h h') : ({ slice := .from (k.stack.slice.val.set (k.stack.slice.val.length-1) y) h } : alloc.vec.Vec (Selected × Std.Usize)) =
      .from (before ++ [y]) h' := by
    apply alloc.vec.Vec.ext
    change (Slice.from _ h).val = _
    have : k.stack.slice.val = before ++ [x] := is
    simp [this]
  unfold Walk.follow_loop.body
  simp only [alloc.vec.Vec.deref_mut,core.slice.Slice.last_mut,lift,bind_ok,bind_tc_ok,uncurry,last]
  have full : (before ++ [x]).length ≤ Std.Usize.max := by rw [← is]; exact k.stack.property
  have here : (alloc.vec.Vec.from (before ++ [x]) full).pop = ok (some x,.from before (by simp at full; omega)) :=
    alloc.vec.Vec.pop_last _ _ _ (by simp)
  have put' (y : Selected × Std.Usize) := put y (by rw [List.length_set]; exact k.stack.slice.property) (by simpa using full)
  simp only [put',here,core.option.Option.unwrap,Result.ofOption,lift,bind_ok,bind_tc_ok,uncurry]
  first
  | exact ⟨x.2 + 1#usize,fun _ h _ => h,rfl⟩
  | exact ⟨ok (Std.Usize.wrapping_add x.2 1#usize),fun _ _ h => congrArg ok h,by simp only [bind_ok,bind_tc_ok]; rfl⟩

/-- `refer` is the walk's step for a reference. -/
theorem refer_is {top id : Std.Usize} {r : Nat} (h : Holds w names members s left n) (wait : Waiting w names s left n.pending r)
    (low : r ≤ top.val+1) (known : s.registered id.val = decide (id.val ≤ top.val)) (lt : id.val < names) :
    ∃ o n', Names.refer n id top = ok (o,n') ∧ n'.pending.val.length = n.pending.val.length ∧
      Holds w names members (w.step s (.refer id.val)).1 (left.take (w.step s (.refer id.val)).2).1 n' ∧
      Waiting w names (w.step s (.refer id.val)).1 (left.take (w.step s (.refer id.val)).2).1 n'.pending r ∧
      match o with
      | none => left.take (w.step s (.refer id.val)).2 = (left,[])
      | some m => m.val < members ∧ (left.take (w.step s (.refer id.val)).2).2 = w.work m.val ∧ left.work? m.val = some (w.work m.val) ∧
          (left.take (w.step s (.refer id.val)).2).1.work? m.val = none := by
  have asked : (w.step s (.refer id.val)).2 = if id.val ≤ top.val then w.asks s id.val else [] := by simp only [World.step,known,decide_eq_true_eq]
  unfold Names.refer
  by_cases le : id.val ≤ top.val
  · have le' : id ≤ top := le
    rw [asked,ite_eq_left le,ite_eq_left le']
    obtain ⟨o,n',run,same,hold,found⟩ := pull_is h lt
    refine ⟨o,n',run,by rw [same],hold.frame (v := n'.pending) (fun _ => rfl) rfl,by rw [same]; exact wait.referred id.val,?_⟩
    match o with
    | none => exact found.1
    | some m =>
      obtain ⟨small,asks,there⟩ := found
      refine ⟨small,?_,there,?_⟩
      · rw [asks,CoreLink.Pool.take]; simp only [there]; simp [CoreLink.Pool.take]
      · rw [asks,CoreLink.Pool.take]; simp only [there]; simp [CoreLink.Pool.take,CoreLink.Pool.work?_taken]
  · have le' : ¬ id ≤ top := le
    rw [asked,ite_eq_right le,ite_eq_right le']
    obtain ⟨v,run,size,now⟩ := wait_is n (id := id) (by have := h.room; omega)
    refine ⟨none,_,by simp only [run,lift,bind_ok,bind_tc_ok],size,h.frame (fun _ => rfl) size,?_,rfl⟩
    exact wait.waited lt (by omega) now

theorem todo_push (stack : List (Selected × Std.Usize)) (x : Selected × Std.Usize) : todo w (stack ++ [x]) = rest w x ++ todo w stack := by
  simp [todo]

theorem follow_is {refs f soon} {top : Std.Usize} {r : Nat} (g : Given many call tell w names members refs f) (low : r ≤ top.val+1)
    {s : MachoLoading.State} {left : Pool Task} {k : Walk F L} (h : Fits w names members refs f soon s left k)
    (wait : Waiting w names s left k.names.pending r) (known : ∀ i < names, s.registered i = decide (i ≤ top.val)) :
    ∃ t left' k', w.walk.go s left (todo w k.stack.val) [] = .ok (t,left') ∧ k'.stack.val = [] ∧
      loops many call tell k top = ok (k'.undefined,k'.defined,k'.loaded,k'.names.definers,k'.names.defined,k'.names.pending,k'.names.pulled,
        k'.read,k'.ordered,k'.stack) ∧ k'.names.pending.val.length = k.names.pending.val.length ∧ t.registered = s.registered ∧
      (∀ m, left.work? m = none → left'.work? m = none) ∧
      Fits w names members refs f soon t left' k' ∧ Waiting w names t left' k'.names.pending r := by
  rcases List.eq_nil_or_concat k.stack.val with empty | ⟨before,x,is⟩
  · refine ⟨s,left,k,by rw [empty]; simp [todo,CoreLink.Walk.go],empty,LoopRounds.last ?_,rfl,rfl,fun _ h => h,h,wait⟩
    have : k.stack.slice.val.getLast? = none := by change k.stack.val.getLast? = none; rw [empty]; rfl
    unfold Walk.follow_loop.body
    simp only [alloc.vec.Vec.deref_mut,core.slice.Slice.last_mut,lift,bind_ok,bind_tc_ok,uncurry,this]
  rw [List.concat_eq_append] at is
  obtain ⟨small,fine⟩ := h.stack x (by rw [is]; simp)
  obtain ⟨v,at_⟩ : ∃ v, refs.val[x.1.member.val]? = some v := ⟨_,List.getElem?_eq_getElem (by rw [g.size]; exact small)⟩
  have read : Slice.index_usize k.undefined x.1.member = ok v := by simp [Slice.index_usize,h.refs,at_]
  obtain ⟨are,ids⟩ := g.refers _ _ at_
  have size : (w.refers x.1.member.val).length = v.val.length := by rw [← are,List.length_map]
  obtain ⟨plus,adds,body⟩ := round (many := many) (call := call) (tell := tell) k top is
  rw [read] at body
  simp only [lift,bind_ok,bind_tc_ok] at body
  rw [is,todo_push]
  by_cases end_ : x.2 = alloc.vec.Vec.len v
  · -- All references are done.
    rw [ite_eq_left end_] at body
    have at_end : x.2.val = v.val.length := by rw [end_]; rfl
    have over : rest w x = [.finish x.1.member.val] := by simp [rest,at_end,size]
    have := h.count
    have cap := (Fits.few h small)
    obtain ⟨done_,push,dv⟩ := Straight.result (alloc.vec.Vec.push_spec k.ordered x.1 (by
      have a : k.ordered.val.length = s.placed.length := by rw [← h.placed,List.length_map]
      have b : 0 < k.stack.val.length := by rw [is]; simp
      have c := h.read; scalar_tac))
    rw [push] at body
    simp only [lift,bind_ok,bind_tc_ok] at body
    have shorter : before.length ≤ Std.Usize.max := by have := k.stack.property; rw [is] at this; simp at this; omega
    have h' : Fits w names members refs f soon (w.step s (.finish x.1.member.val)).1 left { k with stack := .from before shorter, ordered := done_ } := by
      refine ⟨h.refs,h.given,h.holds.frame (v := k.names.pending) (fun _ => rfl) rfl,h.read,?_,fun y hy => ?_,fun y hy => ?_,?_,h.once,h.gone,h.soon⟩
      · simp [dv,h.placed,World.step]
      · refine h.reads y ?_
        simp only [dv,alloc.vec.Vec.from_val,is,List.mem_append,List.mem_singleton,List.map_append,List.map_cons,List.map_nil] at hy ⊢
        tauto
      · exact h.stack y (by rw [is]; simp only [alloc.vec.Vec.from_val] at hy; simp [hy])
      · rw [is] at this
        simp only [World.step,alloc.vec.Vec.from_val,List.length_append,List.length_singleton] at this ⊢; omega
    obtain ⟨t,left',k',go,empty,run,same,reg,less,fits,waits_⟩ := follow_is g low h' (wait.finished _) known
    refine ⟨t,left',k',?_,empty,(LoopRounds.more body).trans run,same,reg,less,fits,waits_⟩
    rw [over,List.singleton_append,go_step]
    rw [alloc.vec.Vec.from_val] at go; exact go
  · rw [ite_eq_right end_] at body
    have inside : x.2.val < v.val.length := by
      have : x.2.val ≠ v.val.length := fun e => end_ (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨id,at_id⟩ : ∃ id, v.val[x.2.val]? = some id := ⟨_,List.getElem?_eq_getElem inside⟩
    obtain ⟨next,run,run',nv⟩ := Straight.plusSize x.2 1#usize (by have := v.property; scalar_tac)
    have nv : next.val = x.2.val+1 := nv
    have small_id := ids id (List.mem_of_getElem? at_id)
    have over : rest w x = .refer id.val :: rest w (x.1,next) := by
      have : (w.refers x.1.member.val)[x.2.val]? = some id.val := by rw [← are,List.getElem?_map,at_id]; rfl
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp this
      simp only [rest,nv]
      rw [List.drop_eq_getElem_cons lt,eq]; rfl
    obtain ⟨o,n',refer,size',hold,wait',found⟩ := refer_is h.holds wait low (known _ small_id) small_id
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,at_id,adds next run run',refer,lift,bind_ok,bind_tc_ok,uncurry] at body
    have longer : (before ++ [(x.1,next)]).length ≤ Std.Usize.max := by have := k.stack.property; rw [is] at this; simpa using this
    have less : ∀ m, left.work? m = none → (left.take (w.step s (.refer id.val)).2).1.work? m = none := fun m gone => by
      obtain ⟨taken,_,_,_,others⟩ := CoreLink.Pool.take_exact (p := left) (is := (w.step s (.refer id.val)).2)
      rw [others m,gone,ite_self]
    have h' := h.next (y := (x.1,next)) (st := .from _ longer) (t := (w.step s (.refer id.val)).1) rfl rfl hold less is (by simp) rfl (by simp only [nv,size]; omega)
    rw [over,List.cons_append,go_step]
    match o with
    | none =>
      rw [found] at h' wait' ⊢
      obtain ⟨t,left',k',go,empty,run,same,reg,less',fits,waits_⟩ := follow_is g low h' wait' known
      refine ⟨t,left',k',?_,empty,(LoopRounds.more body).trans run,same.trans size',reg,less',fits,waits_⟩
      rw [List.nil_append,← todo_push]; simpa using go
    | some m =>
      obtain ⟨lt,work,there,gone⟩ := found
      have new : m.val ∉ s.loaded := fun hm => by have := (h.gone _ hm).2.1; rw [there] at this; cases this
      have new' : m.val ∉ soon := fun hm => by have := h.soon _ hm; rw [there] at this; cases this
      obtain ⟨k2,load,pend,front,fits2⟩ := load_is g h' (some id) lt gone new new'
      simp only [load,lift,bind_ok,bind_tc_ok] at body
      obtain ⟨t,left',k',go,empty,run,same,reg,less',fits,waits_⟩ := follow_is g low fits2 (by rw [pend]; exact wait'.started m.val) known
      refine ⟨t,left',k',?_,empty,(LoopRounds.more body).trans run,same.trans (by rw [pend]; exact size'),reg,fun a ha => less' a (less a ha),fits,waits_⟩
      rw [work,World.work,List.cons_append,go_step,← go,front]
      simp [World.step,CoreLink.Pool.take,todo_push]
termination_by (left.left,(todo w k.stack.val).length)
decreasing_by
  · simp only [is,List.concat_eq_append,todo_push,over]; exact .right _ (by simp)
  · simp only [found,is,List.concat_eq_append,alloc.vec.Vec.from_val,todo_push,over]; exact .right _ (by simp)
  · refine .left _ _ ?_
    rcases CoreLink.Pool.take_left (p := left) (is := (w.step s (.refer id.val)).2) with lt | eq
    · exact lt
    · rw [eq] at work; simp [World.work] at work

#print axioms refer_is
#print axioms follow_is
end MachoLoads
