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

variable {N D F L I : Type} {means : N → MachoLoading.State → Pool Task → Prop} {inst : bald_macho_driver_selection.Names N} {many : core.iter.traits.collect.IntoIterator D Std.Usize I} {call : core.ops.function.Fn F Std.Usize D}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}
  {w : World} {names members : Nat} {s : MachoLoading.State} {left : Pool Task}

theorem define_loop_is {v : alloc.vec.Vec Bool} {f : Nat → Bool} {it : I} {ids : List Std.Usize} (read : Reads many.iteratorInst.next it ids) :
    Flags v names f → (∀ id ∈ ids, id.val < names) → ∃ v', Known.define_loop many it v = ok v' ∧
      Flags v' names (fun i => decide (i ∈ ids.map (·.val)) || f i) := by
  induction read generalizing v f with
  | nil stop => exact fun h _ => ⟨v,LoopRounds.last (by simp only [Known.define_loop.body,stop,lift,bind_ok,bind_tc_ok]; rfl),h.same fun i _ => by simp⟩
  | @cons i j x xs step _ ih =>
    intro h small
    obtain ⟨y,run,h'⟩ := h.put (small x (by simp))
    obtain ⟨v',go,fl⟩ := ih h' fun id m => small id (by simp [m])
    refine ⟨v',(LoopRounds.more ?_).trans go,fl.same fun i _ => ?_⟩
    · simp only [Known.define_loop.body,step,run,lift,bind_ok,bind_tc_ok,uncurry]
    · by_cases a : i = x.val <;> by_cases b : i ∈ xs.map (·.val) <;> simp_all [mark]

/-- What a loop needs of the names, in whatever way they are kept. `means` says when they stand for a state. -/
structure Lawful (inst : bald_macho_driver_selection.Names N) (w : World) (names members : Nat) (means : N → MachoLoading.State → Pool Task → Prop) : Prop where
  define : ∀ {T J : Type} (many : core.iter.traits.collect.IntoIterator T Std.Usize J) {n s left} (m : Nat) {t : T} {it : J} {ids : List Std.Usize},
    means n s left → many.into_iter t = ok it → Reads many.iteratorInst.next it ids → ids.map (·.val) = w.defines m → (∀ id ∈ ids, id.val < names) →
    ∃ n', inst.define many n t = ok n' ∧ means n' (w.step s (.start m)).1 left
  refer : ∀ {n s left} {id : Std.Usize}, means n s left → id.val < names → ∃ o n', inst.refer n id = ok (o,n') ∧
    means n' (w.step s (.refer id.val)).1 (left.take (w.step s (.refer id.val)).2).1 ∧
    match o with
    | none => left.take (w.step s (.refer id.val)).2 = (left,[])
    | some m => m.val < members ∧ (left.take (w.step s (.refer id.val)).2).2 = w.work m.val ∧ left.work? m.val = some (w.work m.val) ∧
        (left.take (w.step s (.refer id.val)).2).1.work? m.val = none
  finish : ∀ {n s left} (m : Nat), means n s left → means n (w.step s (.finish m)).1 left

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
structure Fits (means : N → MachoLoading.State → Pool Task → Prop) (w : World) (names members : Nat) (refs : Slice (alloc.vec.Vec Std.Usize)) (f : F) (soon : List Nat) (s : MachoLoading.State)
    (left : Pool Task) (k : Walk N F L) : Prop where
  refs : k.undefined = refs
  given : k.defined = f
  means : means k.names s left
  read : k.read.val = s.loaded.length
  placed : k.ordered.val.map (·.member.val) = s.placed
  /-- `read` is the member's place in the order of loading. -/
  reads : ∀ x ∈ k.ordered.val ++ k.stack.val.map (·.1), s.loaded[x.read.val]? = some x.member.val
  stack : ∀ x ∈ k.stack.val, x.1.member.val < members ∧ x.2.val ≤ (w.refers x.1.member.val).length
  count : s.loaded.length = s.placed.length + k.stack.val.length
  once : s.loaded.Nodup
  gone : ∀ m ∈ s.loaded, m < members ∧ left.work? m = none ∧ m ∉ soon
  soon : ∀ m ∈ soon, left.work? m = none
  apart : ((k.ordered.val ++ k.stack.val.map (·.1)).map (·.read.val)).Nodup

theorem Fits.few {refs f soon} {k : Walk N F L} (h : Fits means w names members refs f soon s left k) {m : Nat} (lt : m < members) (new : m ∉ s.loaded) :
    s.loaded.length < members := by
  have : (m :: s.loaded).length ≤ (List.range members).length := by
    refine List.Subperm.length_le (List.subperm_of_subset (List.nodup_cons.mpr ⟨new,h.once⟩) fun x hx => ?_)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_range.mpr lt
    · exact List.mem_range.mpr (h.gone x hx).1
  simpa using this

theorem load_is {refs f soon} {k : Walk N F L} (law : Lawful inst w names members means) (g : Given many call tell w names members refs f) (h : Fits means w names members refs f soon s left k)
    {m : Std.Usize} (why : Option Std.Usize) (lt : m.val < members) (gone : left.work? m.val = none) (new : m.val ∉ s.loaded) (now : m.val ∉ soon) :
    ∃ k', Walk.load inst many call tell k m why = ok k' ∧
      todo w k'.stack.val = (w.refers m.val).map .refer ++ [.finish m.val] ++ todo w k.stack.val ∧
      Fits means w names members refs f soon (w.step s (.start m.val)).1 left k' := by
  obtain ⟨l',told⟩ := g.tells k.loaded (m,why)
  obtain ⟨t,it,ids,given,into,read,are,small⟩ := g.defines m lt
  obtain ⟨n',go,means'⟩ := law.define many m.val h.means into read are small
  have few := h.few lt new
  have cap : members ≤ Std.Usize.max := by rw [← g.size]; exact refs.property
  obtain ⟨st,push,stv⟩ := Straight.result (alloc.vec.Vec.push_spec k.stack (({ member := m, read := k.read } : Selected),0#usize) (by have := h.count; omega))
  obtain ⟨r',run,run',rv⟩ := Straight.plusSize k.read 1#usize (by have := h.read; scalar_tac)
  have rv : r'.val = k.read.val+1 := rv
  refine ⟨{ k with loaded := l', names := n', stack := st, read := r' },?_,?_,?_⟩
  · simp only [Walk.load,told,h.given,given,go,push,run,run',lift,bind_ok,bind_tc_ok]
    rfl
  · simp only [stv,todo,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.flatMap_cons,rest]
    rfl
  · refine ⟨h.refs,h.given,means',?_,h.placed,?_,?_,?_,?_,?_,h.soon,?_⟩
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
    · simp only [stv,List.map_append,← List.append_assoc,List.map_cons,List.map_nil]
      rw [← List.map_append]
      refine List.nodup_append.mpr ⟨h.apart,by simp,fun a ha b hb e => ?_⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain rfl := List.mem_singleton.mp hb
      have := (List.getElem?_eq_some_iff.mp (h.reads x hx)).1
      have := h.read
      omega

/-- The same after a change of the names and the innermost place. -/
theorem Fits.next {refs f soon} {k : Walk N F L} (h : Fits means w names members refs f soon s left k) {t : MachoLoading.State} {left' : Pool Task}
    {n : N} {st : alloc.vec.Vec (Selected × Std.Usize)} {before : List (Selected × Std.Usize)} {x y : Selected × Std.Usize}
    (loaded : t.loaded = s.loaded) (placed : t.placed = s.placed) (hold : means n t left')
    (less : ∀ m, left.work? m = none → left'.work? m = none) (is : k.stack.val = before ++ [x]) (is' : st.val = before ++ [y]) (same : y.1 = x.1)
    (fine : y.2.val ≤ (w.refers y.1.member.val).length) :
    Fits means w names members refs f soon t left' { k with names := n, stack := st } := by
  refine ⟨h.refs,h.given,hold,by rw [loaded]; exact h.read,by rw [placed]; exact h.placed,fun z hz => ?_,fun z hz => ?_,?_,by rw [loaded]; exact h.once,?_,fun m hm => less m (h.soon m hm),?_⟩
  · rw [loaded]; refine h.reads z ?_
    simpa [is,is',same] using hz
  · simp only [is',List.mem_append,List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact h.stack z (by rw [is]; simp [hz])
    · exact ⟨by rw [same]; exact (h.stack x (by rw [is]; simp)).1,fine⟩
  · rw [loaded,placed,h.count,is,is']; simp
  · rw [loaded]; exact fun m hm => ⟨(h.gone m hm).1,less m (h.gone m hm).2.1,(h.gone m hm).2.2⟩
  · simpa [is,is',same] using h.apart

/-- `follow` as a walk that starts and ends with the same kind of state. -/
def loops (inst : bald_macho_driver_selection.Names N) (many : core.iter.traits.collect.IntoIterator D Std.Usize I) (call : core.ops.function.Fn F Std.Usize D)
    (tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit) (k : Walk N F L) :=
  Walk.follow_loop inst many call tell k.undefined k.defined k.loaded k.names k.stack k.read k.ordered

/-- One round of `follow`, with the stack as a list. `plus` is the sum with or without an overflow check. -/
theorem round (k : Walk N F L) {before : List (Selected × Std.Usize)} {x : Selected × Std.Usize} (is : k.stack.val = before ++ [x]) :
    ∃ plus : Result Std.Usize, (∀ next, x.2 + 1#usize = ok next → Std.Usize.wrapping_add x.2 1#usize = next → plus = ok next) ∧
    Walk.follow_loop.body inst many call tell k.undefined k.defined k.loaded k.names k.stack k.read k.ordered = (do
      let references ← Slice.index_usize k.undefined x.1.member
      if x.2 = alloc.vec.Vec.len references then do
        let done_ ← alloc.vec.Vec.push k.ordered x.1
        ok (.cont (k.undefined,k.defined,k.loaded,k.names,.from before (by have := k.stack.property; rw [is] at this; simp at this; omega),k.read,done_))
      else do
        let id ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) references x.2
        let next ← plus
        let (o,n) ← inst.refer k.names id
        let st : alloc.vec.Vec (Selected × Std.Usize) := .from (before ++ [(x.1,next)]) (by have := k.stack.property; rw [is] at this; simpa using this)
        match o with
        | none => ok (.cont (k.undefined,k.defined,k.loaded,n,st,k.read,k.ordered))
        | some member => do
          let k' ← Walk.load inst many call tell { k with names := n, stack := st } member (some id)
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

theorem todo_push (stack : List (Selected × Std.Usize)) (x : Selected × Std.Usize) : todo w (stack ++ [x]) = rest w x ++ todo w stack := by
  simp [todo]

theorem follow_is {refs f soon} (law : Lawful inst w names members means) (g : Given many call tell w names members refs f)
    {s : MachoLoading.State} {left : Pool Task} {k : Walk N F L} (h : Fits means w names members refs f soon s left k) :
    ∃ t left' k', w.walk.go s left (todo w k.stack.val) [] = .ok (t,left') ∧ k'.stack.val = [] ∧
      loops inst many call tell k = ok (k'.undefined,k'.defined,k'.loaded,k'.names,k'.read,k'.ordered,k'.stack) ∧ t.registered = s.registered ∧
      Fits means w names members refs f soon t left' k' := by
  rcases List.eq_nil_or_concat k.stack.val with empty | ⟨before,x,is⟩
  · refine ⟨s,left,k,by rw [empty]; simp [todo,CoreLink.Walk.go],empty,LoopRounds.last ?_,rfl,h⟩
    have : k.stack.slice.val.getLast? = none := by change k.stack.val.getLast? = none; rw [empty]; rfl
    unfold Walk.follow_loop.body
    simp only [alloc.vec.Vec.deref_mut,core.slice.Slice.last_mut,lift,bind_ok,bind_tc_ok,uncurry,this]
  rw [List.concat_eq_append] at is
  obtain ⟨small,fine⟩ := h.stack x (by rw [is]; simp)
  obtain ⟨v,at_⟩ : ∃ v, refs.val[x.1.member.val]? = some v := ⟨_,List.getElem?_eq_getElem (by rw [g.size]; exact small)⟩
  have read : Slice.index_usize k.undefined x.1.member = ok v := by simp [Slice.index_usize,h.refs,at_]
  obtain ⟨are,ids⟩ := g.refers _ _ at_
  have size : (w.refers x.1.member.val).length = v.val.length := by rw [← are,List.length_map]
  obtain ⟨plus,adds,body⟩ := round (inst := inst) (many := many) (call := call) (tell := tell) k is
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
    have h' : Fits means w names members refs f soon (w.step s (.finish x.1.member.val)).1 left { k with stack := .from before shorter, ordered := done_ } := by
      refine ⟨h.refs,h.given,law.finish _ h.means,h.read,?_,fun y hy => ?_,fun y hy => ?_,?_,h.once,h.gone,h.soon,?_⟩
      · simp [dv,h.placed,World.step]
      · refine h.reads y ?_
        simp only [dv,alloc.vec.Vec.from_val,is,List.mem_append,List.mem_singleton,List.map_append,List.map_cons,List.map_nil] at hy ⊢
        tauto
      · exact h.stack y (by rw [is]; simp only [alloc.vec.Vec.from_val] at hy; simp [hy])
      · rw [is] at this
        simp only [World.step,alloc.vec.Vec.from_val,List.length_append,List.length_singleton] at this ⊢; omega
      · refine (List.Perm.nodup_iff ?_).mp h.apart
        simp only [dv,alloc.vec.Vec.from_val,is,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
    obtain ⟨t,left',k',go,empty,run,reg,fits⟩ := follow_is law g h'
    refine ⟨t,left',k',?_,empty,(LoopRounds.more body).trans run,reg,fits⟩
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
    obtain ⟨o,n',refer,hold,found⟩ := law.refer h.means small_id
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,at_id,adds next run run',refer,lift,bind_ok,bind_tc_ok,uncurry] at body
    have longer : (before ++ [(x.1,next)]).length ≤ Std.Usize.max := by have := k.stack.property; rw [is] at this; simpa using this
    have less : ∀ m, left.work? m = none → (left.take (w.step s (.refer id.val)).2).1.work? m = none := fun m gone => by
      obtain ⟨taken,_,_,_,others⟩ := CoreLink.Pool.take_exact (p := left) (is := (w.step s (.refer id.val)).2)
      rw [others m,gone,ite_self]
    have h' := h.next (y := (x.1,next)) (st := .from _ longer) (t := (w.step s (.refer id.val)).1) rfl rfl hold less is (by simp) rfl (by simp only [nv,size]; omega)
    rw [over,List.cons_append,go_step]
    match o with
    | none =>
      rw [found] at h' ⊢
      obtain ⟨t,left',k',go,empty,run,reg,fits⟩ := follow_is law g h'
      refine ⟨t,left',k',?_,empty,(LoopRounds.more body).trans run,reg,fits⟩
      rw [List.nil_append,← todo_push]; simpa using go
    | some m =>
      obtain ⟨lt,work,there,gone⟩ := found
      have new : m.val ∉ s.loaded := fun hm => by have := (h.gone _ hm).2.1; rw [there] at this; cases this
      have new' : m.val ∉ soon := fun hm => by have := h.soon _ hm; rw [there] at this; cases this
      obtain ⟨k2,load,front,fits2⟩ := load_is law g h' (some id) lt gone new new'
      simp only [load,lift,bind_ok,bind_tc_ok] at body
      obtain ⟨t,left',k',go,empty,run,reg,fits⟩ := follow_is law g fits2
      refine ⟨t,left',k',?_,empty,(LoopRounds.more body).trans run,reg,fits⟩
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

/-- Load one member and all that it needs. -/
theorem one_is {refs f soon} (law : Lawful inst w names members means) (g : Given many call tell w names members refs f) {k : Walk N F L}
    (h : Fits means w names members refs f soon s left k) (empty : k.stack.val = [])
    {m : Std.Usize} (why : Option Std.Usize) (lt : m.val < members) (gone : left.work? m.val = none) (new : m.val ∉ s.loaded) (now : m.val ∉ soon)
    (rest : List Task) :
    ∃ t left' k', w.walk.go s left (w.work m.val ++ rest) [] = w.walk.go t left' rest [] ∧
      (∃ k1, Walk.load inst many call tell k m why = ok k1 ∧ Walk.follow inst many call tell k1 = ok k') ∧ k'.stack.val = [] ∧
      t.registered = s.registered ∧ Fits means w names members refs f soon t left' k' := by
  obtain ⟨k1,load,front,fits⟩ := load_is law g h why lt gone new now
  obtain ⟨t,left',k',go,empty',run,reg,fits'⟩ := follow_is law g fits
  refine ⟨t,left',k',?_,⟨k1,load,?_⟩,empty',reg,fits'⟩
  · rw [front,empty] at go
    rw [World.work,List.cons_append,go_step]
    have : todo w [] = [] := rfl
    rw [this,List.append_nil] at go
    change w.walk.go (w.step s (.start m.val)).1 left ([] ++ (_ ++ rest)) [] = _
    rw [List.nil_append,MachoLoading.go_append rfl,go]; rfl
  · unfold loops at run
    simp only [Walk.follow,run,lift,bind_ok,bind_tc_ok,uncurry]

/-- The names and the pool can come to mean something else between two members. -/
theorem Fits.change {refs f soon soon'} {k : Walk N F L} (h : Fits means w names members refs f soon s left k) {t : MachoLoading.State} {left' : Pool Task}
    {means' : N → MachoLoading.State → Pool Task → Prop} {n : N} (m : means' n t left') (loaded : t.loaded = s.loaded) (placed : t.placed = s.placed)
    (less : ∀ a, left.work? a = none → left'.work? a = none) (fewer : ∀ a ∈ soon', a ∈ soon) : Fits means' w names members refs f soon' t left' { k with names := n } := by
  refine ⟨h.refs,h.given,m,?_,?_,?_,h.stack,?_,?_,?_,fun a ha => less a (h.soon a (fewer a ha)),h.apart⟩
  · rw [loaded]; exact h.read
  · rw [placed]; exact h.placed
  · rw [loaded]; exact h.reads
  · rw [loaded,placed]; exact h.count
  · rw [loaded]; exact h.once
  · rw [loaded]; exact fun a ha => ⟨(h.gone a ha).1,less a (h.gone a ha).2.1,fun x => (h.gone a ha).2.2 (fewer a x)⟩

#print axioms follow_is
end MachoLoads
