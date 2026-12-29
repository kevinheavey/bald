import MachoLoads

/-! The whole of `bald_macho_driver_selection::extract`. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open CoreLink (Pool)
namespace MachoLoadAll
open MachoLoading (World Task mark go_step take_settled)
open MachoLoadNames MachoLoads
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {D F L I : Type} {many : core.iter.traits.collect.IntoIterator D Std.Usize I} {call : core.ops.function.Fn F Std.Usize D}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}
  {w : World} {names members : Nat} {s : MachoLoading.State} {left : Pool Task} {n : Names}

/-- Registering names that nothing is left to load for changes nothing else. -/
theorem skip (rest : List Task) : ∀ (count r : Nat) (s : MachoLoading.State), (∀ i, r ≤ i → i < r+count → s.wanted i = true → Settled w s left i) →
    w.walk.go s left ((List.range' r count).map .register ++ rest) [] =
      w.walk.go { s with registered := fun i => decide (r ≤ i ∧ i < r+count) || s.registered i } left rest [] := by
  intro count
  induction count with
  | zero =>
    intro r s _
    have : (fun i => decide (r ≤ i ∧ i < r+0) || s.registered i) = s.registered := by
      funext i; have : ¬ (r ≤ i ∧ i < r+0) := by omega
      simp [this]
    rw [this]; rfl
  | succ count ih =>
    intro r s h
    rw [List.range'_succ,List.map_cons,List.cons_append,go_step]
    have quiet : left.take (w.step s (.register r)).2 = (left,[]) := by
      simp only [World.step]
      split
      · rename_i want; exact take_settled (h r (Nat.le_refl r) (by omega) want)
      · rfl
    rw [quiet,List.nil_append]
    dsimp only
    refine (ih (r+1) (w.step s (.register r)).1 (fun i le lt want => h i (by omega) (by omega) want)).trans ?_
    simp only [World.step]
    congr 2
    funext i
    unfold mark
    by_cases a : i = r
    · subst a; simp
    · have : (r+1 ≤ i ∧ i < r+1+count) ↔ (r ≤ i ∧ i < r+(count+1)) := by omega
      have e : decide (r+1 ≤ i ∧ i < r+1+count) = decide (r ≤ i ∧ i < r+(count+1)) := decide_eq_decide.mpr this
      rw [e]; simp [a]

theorem _root_.MachoLoads.Fits.registered {refs f soon} {k : Walk F L} (h : Fits w names members refs f soon s left k) (g : Nat → Bool) :
    Fits w names members refs f soon { s with registered := g } left k :=
  ⟨h.refs,h.given,h.holds.frame (v := k.names.pending) (fun _ => rfl) rfl,h.read,h.placed,h.reads,h.stack,h.count,h.once,h.gone,h.soon⟩

/-- Load one member and all that it needs. -/
theorem one_is {refs f soon} {top : Std.Usize} {r : Nat} (g : Given many call tell w names members refs f) (low : r ≤ top.val+1) {k : Walk F L}
    (h : Fits w names members refs f soon s left k) (empty : k.stack.val = []) (wait : Waiting w names s left k.names.pending r)
    (known : ∀ i < names, s.registered i = decide (i ≤ top.val))
    {m : Std.Usize} (why : Option Std.Usize) (lt : m.val < members) (gone : left.work? m.val = none) (new : m.val ∉ s.loaded) (now : m.val ∉ soon)
    (rest : List Task) :
    ∃ t left' k', w.walk.go s left (w.work m.val ++ rest) [] = w.walk.go t left' rest [] ∧
      (∃ k1, Walk.load many call tell k m why = ok k1 ∧ Walk.follow many call tell k1 top = ok k') ∧ k'.stack.val = [] ∧
      t.registered = s.registered ∧ Fits w names members refs f soon t left' k' ∧ Waiting w names t left' k'.names.pending r := by
  obtain ⟨k1,load,pend,front,fits⟩ := load_is g h why lt gone new now
  obtain ⟨t,left',k',go,empty',run,_,reg,_,fits',wait'⟩ := follow_is g low fits (by rw [pend]; exact wait.started m.val) known
  refine ⟨t,left',k',?_,⟨k1,load,?_⟩,empty',reg,fits',wait'⟩
  · rw [front,empty] at go
    rw [World.work,List.cons_append,go_step]
    have : todo w [] = [] := rfl
    rw [this,List.append_nil] at go
    change w.walk.go (w.step s (.start m.val)).1 left ([] ++ (_ ++ rest)) [] = _
    rw [List.nil_append,MachoLoading.go_append rfl,go]; rfl
  · unfold loops at run
    simp only [Walk.follow,run,lift,bind_ok,bind_tc_ok,uncurry]

/-! ## The members that are loaded first -/

theorem forced_is {refs f} (g : Given many call tell w names members refs f) (small : names ≤ Std.Usize.max) {forced : Slice Std.Usize}
    (able : ∀ m ∈ forced.val, m.val < members) : ∀ (ms : List Std.Usize) (at_ : Nat) (s : MachoLoading.State) (left : Pool Task) (k : Walk F L),
    forced.val.drop at_ = ms → (ms.map (·.val)).Nodup → Fits w names members refs f (ms.map (·.val)) s left k → k.stack.val = [] →
    Waiting w names s left k.names.pending 0 → (∀ i, s.registered i = true) →
    ∃ t left' k', w.walk.go s left ((ms.map (·.val)).flatMap w.work) [] = .ok (t,left') ∧ k'.stack.val = [] ∧
      extract_loop2 many call tell ⟨forced,at_⟩ k.undefined k.defined k.loaded k.names.definers k.names.defined k.names.pending k.names.pulled k.stack
        k.read k.ordered = ok (k'.undefined,k'.defined,k'.loaded,k'.names.definers,k'.names.defined,k'.names.pending,k'.names.pulled,k'.stack,k'.read,
          k'.ordered) ∧ Fits w names members refs f [] t left' k' ∧ Waiting w names t left' k'.names.pending 0 := by
  intro ms
  induction ms with
  | nil =>
    intro at_ s left k from_ _ h empty wait _
    refine ⟨s,left,k,by simp [CoreLink.Walk.go],empty,LoopRounds.last ?_,h,wait⟩
    simp only [extract_loop2.body,LoopRounds.noItem _ _ from_,lift,bind_ok,bind_tc_ok,uncurry]
  | cons m ms ih =>
    intro at_ s left k from_ nodup h empty wait all
    obtain ⟨next,from_',mem⟩ := LoopRounds.item _ _ _ _ from_
    rw [List.map_cons,List.nodup_cons] at nodup
    have h' : Fits w names members refs f (ms.map (·.val)) s left k :=
      ⟨h.refs,h.given,h.holds,h.read,h.placed,h.reads,h.stack,h.count,h.once,fun a ha => ⟨(h.gone a ha).1,(h.gone a ha).2.1,fun x => (h.gone a ha).2.2 (by simp only [List.map_cons,List.mem_cons]; exact .inr x)⟩,
        fun a ha => h.soon a (by simp only [List.map_cons,List.mem_cons]; exact .inr ha)⟩
    obtain ⟨t,left',k1,go,⟨k0,load,follow⟩,empty',reg,fits,wait'⟩ := one_is (top := core.num.Usize.MAX) g (Nat.zero_le _) h' empty wait
      (fun i lt => by rw [all]; simp only [core.num.Usize.MAX,true_eq_decide_iff]; scalar_tac) none (able m mem) (h.soon _ (by simp)) (fun x => (h.gone _ x).2.2 (by simp)) nodup.1
      ((ms.map (·.val)).flatMap w.work)
    obtain ⟨t',left'',k',go',empty'',run,fits',wait''⟩ := ih (at_+1) t left' k1 from_' nodup.2 fits empty' wait' (fun i => by rw [reg]; exact all i)
    refine ⟨t',left'',k',?_,empty'',(LoopRounds.more ?_).trans run,fits',wait''⟩
    · rw [List.map_cons,List.flatMap_cons,go]; exact go'
    · simp only [extract_loop2.body,next,lift,bind_ok,bind_tc_ok,uncurry]
      simp only [load,follow,lift,bind_ok,bind_tc_ok]

/-! ## The archives' names, in order -/

theorem names_are {refs f} (g : Given many call tell w names members refs f) (small : names ≤ Std.Usize.max) (todo_ : Nat) :
    ∀ (r : Nat) (word : Std.Usize) (s : MachoLoading.State) (left : Pool Task) (k : Walk F L), names - r = todo_ →
    Fits w names members refs f [] s left k → k.stack.val = [] → Waiting w names s left k.names.pending r → 64*word.val ≤ r →
    (∀ i < names, s.registered i = decide (i < r)) →
    ∃ (t : MachoLoading.State) (left' : Pool Task) (k' : Walk F L), w.walk.go s left ((List.range' r (names-r)).map .register) [] = .ok (t,left') ∧ k'.stack.val = [] ∧
      extract_loop3 many call tell word k.undefined k.defined k.loaded k.names.definers k.names.defined k.names.pending k.names.pulled k.stack
        k.read k.ordered = ok k'.ordered ∧ Fits w names members refs f [] t left' k' := by
  induction todo_ using Nat.strongRecOn with
  | ind todo_ ih =>
  intro r word s left k size h empty wait low known
  obtain ⟨o,n',word',run,_,found⟩ := register_is _ h.holds wait low (Nat.le_refl _) small
  match o with
  | none =>
    refine ⟨_,left,k,?_,empty,LoopRounds.last ?_,h.registered (fun i => decide (r ≤ i ∧ i < r+(names-r)) || s.registered i)⟩
    · rw [← List.append_nil (List.map _ _),skip [] _ r s (fun i le lt want => found.2 i (by omega) le want)]
      rw [CoreLink.Walk.go]
    · simp only [extract_loop3.body,run,lift,bind_ok,bind_tc_ok,uncurry]
  | some (m,id) =>
    obtain ⟨le,lt,before,want,fine,asks,there,low',hold,wait'⟩ := found
    have split : List.range' r (names-r) = List.range' r (id.val-r) ++ id.val :: List.range' (id.val+1) (names-(id.val+1)) := by
      rw [show names-r = (id.val-r)+(names-id.val) by omega,← List.range'_append_1,show names-id.val = (names-(id.val+1))+1 by omega,
        show r+(id.val-r) = id.val by omega,List.range'_succ]
    let s1 : MachoLoading.State := { s with registered := fun i => decide (r ≤ i ∧ i < r+(id.val-r)) || s.registered i }
    let s2 := (w.step s1 (.register id.val)).1
    have gone : (left.take (w.asks s id.val)).1.work? m.val = none := by
      rw [asks,Pool.take]; simp only [there]; simp [Pool.take,Pool.work?_taken]
    have work : (left.take (w.asks s id.val)).2 = w.work m.val := by rw [asks,Pool.take]; simp only [there]; simp [Pool.take]
    have less : ∀ a, left.work? a = none → (left.take (w.asks s id.val)).1.work? a = none := fun a ha => by
      obtain ⟨_,_,_,_,others⟩ := Pool.take_exact (p := left) (is := w.asks s id.val)
      rw [others a,ha,ite_self]
    have h2 : Fits w names members refs f [] s2 (left.take (w.asks s id.val)).1 { k with names := n' } :=
      ⟨h.refs,h.given,hold.frame (v := n'.pending) (fun _ => rfl) rfl,h.read,h.placed,h.reads,h.stack,h.count,h.once,
        fun a ha => ⟨(h.gone a ha).1,less a (h.gone a ha).2.1,(h.gone a ha).2.2⟩,by simp⟩
    have new : m.val ∉ s.loaded := fun hm => by have := (h.gone _ hm).2.1; rw [there] at this; cases this
    obtain ⟨t,left',k1,go,⟨k0,load,follow⟩,empty',reg,fits,wait2⟩ := one_is (top := id) (r := id.val+1) g (Nat.le_refl _) h2 empty wait'
      (fun i li => by
        simp only [s2,s1,World.step,mark,known i li]
        by_cases a : i = id.val
        · simp [a]
        · by_cases b : i < r
          · have : i ≤ id.val := by omega
            simp [b,this]
          · by_cases c : i < id.val
            · have x : r ≤ i ∧ i < r+(id.val-r) := by omega
              have : i ≤ id.val := by omega
              simp [x,this]
            · have x : ¬ (r ≤ i ∧ i < r+(id.val-r)) := by omega
              have : ¬ i ≤ id.val := by omega
              simp [a,b,x,this]) (some id) fine gone new (by simp) ((List.range' (id.val+1) (names-(id.val+1))).map .register)
    obtain ⟨t',left'',k',go',empty'',run',fits'⟩ := ih (names-(id.val+1)) (by omega) (id.val+1) word' t left' k1 rfl fits empty' wait2 (by omega)
      (fun i li => by
        rw [reg]
        simp only [s2,s1,World.step,mark,known i li]
        by_cases a : i = id.val
        · simp [a]
        · by_cases b : i < r
          · have : i < id.val+1 := by omega
            simp [b,this]
          · by_cases c : i < id.val
            · have x : r ≤ i ∧ i < r+(id.val-r) := by omega
              have : i < id.val+1 := by omega
              simp [x,this]
            · have x : ¬ (r ≤ i ∧ i < r+(id.val-r)) := by omega
              have : ¬ i < id.val+1 := by omega
              simp [a,b,x,this])
    refine ⟨t',left'',k',?_,empty'',(LoopRounds.more ?_).trans run',fits'⟩
    · rw [split,List.map_append,skip _ _ r s (fun i le' lt' want' => before i (by omega) le' want'),List.map_cons,go_step]
      have : (w.step s1 (.register id.val)).2 = w.asks s id.val := by simp only [World.step,s1,want,ite_true]; rfl
      change w.walk.go s2 (left.take (w.step s1 (.register id.val)).2).1 ((left.take (w.step s1 (.register id.val)).2).2 ++ _) [] = _
      rw [this,work,go]; exact go'
    · simp only [extract_loop3.body,run,lift,bind_ok,bind_tc_ok,uncurry]
      simp only [load,follow,lift,bind_ok,bind_tc_ok]

/-! ## What comes before -/

theorem roots_is {R J : Type} {roots : core.iter.traits.collect.IntoIterator R Std.Usize J} {it : J} {ids : List Std.Usize}
    (read : Reads roots.iteratorInst.next it ids) : ∀ (n : Names), (∀ id ∈ ids, id.val < 64*n.pending.val.length) →
    ∃ v, extract_loop0 many roots it n.definers n.defined n.pending n.pulled = ok (n.definers,n.defined,v,n.pulled) ∧
      v.val.length = n.pending.val.length ∧ ∀ i, waits v i = (decide (i ∈ ids.map (·.val)) || waits n.pending i) := by
  induction read with
  | nil stop => exact fun n _ => ⟨n.pending,LoopRounds.last (by simp only [extract_loop0.body,stop,lift,bind_ok,bind_tc_ok,uncurry]),rfl,fun i => by simp⟩
  | @cons i j x xs step _ ih =>
    intro n small
    obtain ⟨v,run,size,now⟩ := wait_is n (small x (by simp))
    obtain ⟨v',go,size',now'⟩ := ih { n with pending := v } (fun id m => by rw [size]; exact small id (by simp [m]))
    refine ⟨v',(LoopRounds.more ?_).trans go,size'.trans size,fun i => ?_⟩
    · simp only [extract_loop0.body,step,lift,bind_ok,bind_tc_ok,uncurry]
      simp only [run,lift,bind_ok,bind_tc_ok]
    · rw [now' i,now i]
      by_cases a : i = x.val <;> by_cases b : i ∈ xs.map (·.val) <;> simp_all

theorem marked_is {forced : Slice Std.Usize} : ∀ (ms : List Std.Usize) (at_ : Nat) (v : alloc.vec.Vec Bool) (f : Nat → Bool), forced.val.drop at_ = ms →
    Flags v members f → (∀ m ∈ ms, m.val < members) →
    ∃ v', extract_loop1 ⟨forced,at_⟩ v = ok v' ∧ Flags v' members (fun i => decide (i ∈ ms.map (·.val)) || f i) := by
  intro ms
  induction ms with
  | nil => exact fun at_ v f from_ h _ => ⟨v,LoopRounds.last (by simp only [extract_loop1.body,LoopRounds.noItem _ _ from_,lift,bind_ok,bind_tc_ok,uncurry]),h.same fun i _ => by simp⟩
  | cons m ms ih =>
    intro at_ v f from_ h small
    obtain ⟨next,from_',_⟩ := LoopRounds.item _ _ _ _ from_
    obtain ⟨y,run,h'⟩ := h.put (small m (by simp))
    obtain ⟨v',go,fl⟩ := ih (at_+1) _ _ from_' h' fun x hx => small x (by simp [hx])
    refine ⟨v',(LoopRounds.more ?_).trans go,fl.same fun i _ => ?_⟩
    · simp only [extract_loop1.body,next,run,lift,bind_ok,bind_tc_ok,uncurry]
    · by_cases a : i = m.val <;> by_cases b : i ∈ ms.map (·.val) <;> simp_all [mark]

theorem pool_work (m : Nat) : (w.pool members).work? m = if m < members then some (w.work m) else none := by
  unfold World.pool Pool.work?
  by_cases lt : m < members <;> simp [lt]

theorem take_forced : ∀ (ms : List Nat) (left : Pool Task), ms.Nodup → (∀ m ∈ ms, left.work? m = some (w.work m)) →
    (left.take ms).2 = ms.flatMap w.work ∧ ∀ m, (left.take ms).1.work? m = if m ∈ ms then none else left.work? m := by
  intro ms
  induction ms with
  | nil => exact fun left _ _ => ⟨rfl,fun m => by simp [Pool.take]⟩
  | cons m ms ih =>
    intro left nodup there
    rw [List.nodup_cons] at nodup
    obtain ⟨work,rest⟩ := ih (left.setIfInBounds m none) nodup.2 (fun x hx => by
      rw [Pool.work?_taken,ite_eq_right (fun e => nodup.1 (by rwa [e] at hx))]; exact there x (by simp [hx]))
    rw [Pool.take]
    simp only [there m (by simp)]
    refine ⟨by rw [work,List.flatMap_cons],fun x => ?_⟩
    rw [rest x,Pool.work?_taken]
    by_cases a : x = m <;> by_cases b : x ∈ ms <;> simp [a,b]

/-- **Bald loads and places archive members as the walk does.** -/
theorem extract_is {E R I1 I2 : Type} {first : core.iter.traits.collect.IntoIterator E Std.Usize I1} {asked : core.iter.traits.collect.IntoIterator R Std.Usize I2}
    {input : Inputs} {eager : E} {roots : R} {f : F} {l : L} (g : Given many call tell w names members input.undefined f)
    (count : input.definers.val.length = names)
    (definers : ∀ i d, input.definers.val[i]? = some d → w.definer i = if d.val = Std.Usize.max then none else some d.val)
    (able : ∀ i m, w.definer i = some m → m < members)
    {it1 : I1} {eager_ : List Std.Usize} (into1 : first.into_iter eager = ok it1) (read1 : Reads first.iteratorInst.next it1 eager_) (small1 : ∀ i ∈ eager_, i.val < names)
    {it2 : I2} {roots_ : List Std.Usize} (into2 : asked.into_iter roots = ok it2) (read2 : Reads asked.iteratorInst.next it2 roots_) (small2 : ∀ i ∈ roots_, i.val < names)
    (once : (input.forced.val.map (·.val)).Nodup) (fine : ∀ m ∈ input.forced.val, m.val < members) :
    ∃ v t, extract many first asked call tell input eager roots f l = ok v ∧
      w.loads names members (eager_.map (·.val)) (roots_.map (·.val)) (input.forced.val.map (·.val)) = .ok t ∧
      v.val.map (·.member.val) = t.placed ∧ t.loaded.length = t.placed.length ∧ ∀ x ∈ v.val, t.loaded[x.read.val]? = some x.member.val := by
  have small : names ≤ Std.Usize.max := by rw [← count]; exact input.definers.property
  have len1 : (Slice.len input.definers).val = names := by rw [← count]; rfl
  have len2 : (Slice.len input.undefined).val = members := by rw [← g.size]; rfl
  obtain ⟨a,run_a,av,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (Slice.len input.definers) rfl)
  obtain ⟨c,run_c,cv⟩ := Straight.result (UScalar.div_ceil.spec (Slice.len input.definers) 64#usize (by decide))
  obtain ⟨b,run_b,bv,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 c rfl)
  obtain ⟨p,run_p,pv,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (Slice.len input.undefined) rfl)
  rw [len1] at av cv; rw [len2] at pv
  have room : names ≤ 64*b.val.length := by
    rw [bv,List.length_replicate,cv]
    have : names ≤ (64#usize : Std.Usize).val • (names ⌈/⌉ (64#usize : Std.Usize).val) := le_smul_ceilDiv (by decide)
    simpa using this
  have idle : ∀ i, waits b i = false := fun i => by
    unfold waits; rw [bv,List.getElem?_replicate]
    split
    · exact Nat.zero_testBit _
    · rfl
  obtain ⟨d,run_d,fd⟩ := define_loop_is (many := first) read1 (Flags.none av) small1
  obtain ⟨e,run_e,size,now⟩ := roots_is (many := many) (roots := asked) read2 { definers := input.definers, defined := d, pending := b, pulled := p }
    (fun i hi => by have := small2 i hi; change _ < 64*b.val.length; omega)
  obtain ⟨q,run_q,fq⟩ := marked_is input.forced.val 0 p _ List.drop_zero (Flags.none pv) fine
  obtain ⟨work,rest⟩ := take_forced (w := w) (input.forced.val.map (·.val)) (w.pool members) once (fun m hm => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    rw [pool_work,ite_eq_left (fine x hx)])
  let s0 : MachoLoading.State := { defined := fun n => decide (n ∈ eager_.map (·.val)), wanted := fun n => decide (n ∈ roots_.map (·.val)), registered := fun _ => true }
  let k0 : Walk F L := ⟨input.undefined,f,l,⟨input.definers,d,e,q⟩,.new _,0#usize,.new _⟩
  have h0 : Fits w names members input.undefined f (input.forced.val.map (·.val)) s0 ((w.pool members).take (input.forced.val.map (·.val))).1 k0 := by
    refine ⟨rfl,rfl,⟨count,definers,able,fd.same fun i _ => by simp [s0],fq.same fun i lt => ?_,fun m lt => ?_,?_⟩,rfl,rfl,?_,?_,rfl,.nil,?_,fun m hm => ?_⟩
    · rw [rest i,pool_work,ite_eq_left lt]
      by_cases x : i ∈ input.forced.val.map (·.val) <;> simp [x]
    · rw [rest m,pool_work,ite_eq_left lt]
      by_cases x : m ∈ input.forced.val.map (·.val) <;> simp [x]
    · rw [size]; exact room
    all_goals first | (rw [rest m]; simp [hm]) | simp [k0,s0,alloc.vec.Vec.new]
  have w0 : Waiting w names s0 ((w.pool members).take (input.forced.val.map (·.val))).1 e 0 := by
    refine ⟨fun i on => ?_,fun i lt _ want => .inl ?_⟩
    · rw [now i,idle i,Bool.or_false,decide_eq_true_eq] at on
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp on
      exact ⟨small2 x hx,Nat.zero_le _,by simp only [s0,decide_eq_true_eq]; exact on⟩
    · rw [now i]; simp only [s0] at want; rw [want]; rfl
  obtain ⟨t,left',k1,go1,empty1,run1,fits1,wait1⟩ := forced_is g small fine input.forced.val 0 s0 _ k0 List.drop_zero once h0 rfl w0 (fun _ => rfl)
  obtain ⟨t',left'',k2,go2,last2,run2,fits2⟩ := names_are g small names 0 0#usize { t with registered := fun _ => false } left' k1 (by omega) (fits1.registered _) empty1 wait1
    (by decide) (fun i _ => by simp)
  refine ⟨k2.ordered,t',?_,?_,fits2.placed,?_,fun x hx => fits2.reads x (List.mem_append.mpr (.inl hx))⟩
  · have run_c' : core.num.Usize.div_ceil (Slice.len input.definers) 64#usize = ok c := run_c
    simp only [extract,run_a,run_c',run_b,run_p,Names.define,into1,run_d,into2,run_e,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      run_q,lift,bind_ok,bind_tc_ok,uncurry]
    have run1 : extract_loop2 many call tell ⟨input.forced,0⟩ input.undefined f l input.definers d e q (.new _) 0#usize (.new _) = _ := run1
    simp only [run1,lift,bind_ok,bind_tc_ok,uncurry]
    exact run2
  · have start : (w.pool members).take (input.forced.val.map (·.val)) = (((w.pool members).take (input.forced.val.map (·.val))).1,(input.forced.val.map (·.val)).flatMap w.work) := by
      rw [← work]
    unfold World.loads
    rw [start]
    simp only [CoreLink.Walk.run]
    change (do let (s,pool) ← w.walk.go s0 _ _ []; _) = _
    rw [go1]
    have : names - 0 = names := rfl
    rw [this] at go2
    change (do let (s,_) ← w.walk.go { t with registered := fun _ => false } left' ((List.range names).map .register) []; return s) = _
    rw [List.range_eq_range',go2]; rfl
  · rw [fits2.count,last2]; rfl

#print axioms forced_is
#print axioms extract_is
end MachoLoadAll
