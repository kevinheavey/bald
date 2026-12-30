import PeScanHeap
import ParLaws

/-! What the walk for GNU ld does with the names that the command line's files ask for (`add_roots`). -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The answers of the closures that are given to the walk: the member that a name's first look finds, when its library is visited for the name,
and the next member that has the name in the library that asks. None of them changes while the walk goes on. -/
structure Answers where
  pick : Std.Usize → Option (Std.Usize × Std.U64)
  arrival : Std.Usize × Std.U64 → Std.Usize → Std.U64
  after : Std.Usize → Std.Usize × Std.U64 → Option (Std.Usize × Std.U64)

variable {D C A : Type} {di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64))}
  {ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64} {ai : core.ops.function.FnMut A (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}

/-- The closures give these answers. -/
structure Answers.Of (x : Answers) (di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64)))
    (ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64) : Prop where
  pick : ∀ d id o d', di.call_mut d id = ok (o,d') → o = x.pick id
  arrival : ∀ c m id e c', ci.call_mut c (m,id) = ok (e,c') → e = x.arrival m id

/-- The iterator gives these items, and then ends as `it'`. -/
inductive Ends {I T : Type} (next : I → Result (Option T × I)) : I → List T → I → Prop
  | done {it it'} (h : next it = ok (none,it')) : Ends next it [] it'
  | more {it it1 it' x xs} (h : next it = ok (some x,it1)) (rest : Ends next it1 xs it') : Ends next it (x::xs) it'

def isDefined (s : bald_archive_extract.IdState) (id : Nat) : Bool := decide (bits s.bits.val id &&& 1 ≠ 0)
def isAsked (s : bald_archive_extract.IdState) (id : Nat) : Bool := decide (bits s.bits.val id &&& 2 ≠ 0)

/-- `t` is `s` where these names were asked for too. -/
structure Asked (s t : bald_archive_extract.IdState) (ids : List Std.Usize) : Prop where
  defined : ∀ a, isDefined t a = isDefined s a
  asked : ∀ a, isAsked t a = (decide (a ∈ names ids) || isAsked s a)

/-- The names that nothing asked for before, and that have no definition. -/
def Fresh (s : bald_archive_extract.IdState) (ids : List Std.Usize) (id : Std.Usize) : Prop := id ∈ ids ∧ isAsked s id.val = false ∧ isDefined s id.val = false

/-- `new` has an entry for each fresh name that `key` finds a place for. -/
structure News (s : bald_archive_extract.IdState) (ids : List Std.Usize) (key : Std.Usize → Option Entry) (new : List Entry) : Prop where
  all : ∀ id, Fresh s ids id → ∀ e, key id = some e → e ∈ new
  just : ∀ e ∈ new, ∃ id, Fresh s ids id ∧ key id = some e

def rootKey (x : Answers) (id : Std.Usize) : Option Entry := (x.pick id).map fun m => (x.arrival m id,0#usize,m.1,m.2,id)

theorem Asked.nil (s : bald_archive_extract.IdState) : Asked s s [] := ⟨fun _ => rfl,fun a => by simp [names]⟩
theorem News.nil (s : bald_archive_extract.IdState) (key) : News s [] key [] := ⟨fun _ f => by simp [Fresh] at f,by simp⟩

/-- One more name is asked for. -/
theorem Asked.snoc {s t u : bald_archive_extract.IdState} {ids : List Std.Usize} {id : Std.Usize} {b : Bool} (h : Asked s t ids)
    (one : bald_archive_extract.IdState.reference t id = ok (.Ok b,u)) : Asked s u (ids ++ [id]) ∧ b = !isAsked t id.val := by
  obtain ⟨new,bits_⟩ := reference_ok one
  refine ⟨⟨fun a => (bits_ a).1.trans (h.defined a),fun a => (bits_ a).2.trans ?_⟩,?_⟩
  · have := h.asked a
    unfold isAsked at this ⊢
    rw [this]
    simp only [names,List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton,Bool.decide_or]
    cases decide (a = id.val) <;> simp
  · rw [new]; unfold isAsked; simp

theorem News.same {s t : bald_archive_extract.IdState} {ids : List Std.Usize} {id : Std.Usize} {key} {new : List Entry} (h : News s ids key new) (a : Asked s t ids)
    (old : isAsked t id.val = true ∨ isDefined t id.val = true ∨ key id = none) : News s (ids ++ [id]) key new := by
  refine ⟨fun i f e k => ?_,fun e m => ?_⟩
  · obtain ⟨m,no,un⟩ := f
    rcases List.mem_append.mp m with m | m
    · exact h.all i ⟨m,no,un⟩ e k
    · cases List.mem_singleton.mp m
      rcases old with old | old | old
      · rw [a.asked,no,Bool.or_false,decide_eq_true_iff] at old
        obtain ⟨j,mj,e'⟩ := List.mem_map.mp old
        cases UScalar.eq_of_val_eq e'
        exact h.all _ ⟨mj,no,un⟩ e k
      · rw [a.defined,un] at old; cases old
      · rw [old] at k; cases k
  · obtain ⟨i,f,k⟩ := h.just e m
    exact ⟨i,⟨by simp [f.1],f.2⟩,k⟩

theorem News.snoc {s t : bald_archive_extract.IdState} {ids : List Std.Usize} {id : Std.Usize} {key} {new new' : List Entry} (h : News s ids key new) (a : Asked s t ids)
    (no : isAsked t id.val = false) (un : isDefined t id.val = false) {e : Entry} (k : key id = some e) (add : new'.Perm (e :: new)) : News s (ids ++ [id]) key new' := by
  have no' : isAsked s id.val = false := by rw [a.asked] at no; exact (Bool.or_eq_false_iff.mp no).2
  refine ⟨fun i f e' k' => add.mem_iff.mpr ?_,fun e' m => ?_⟩
  · rcases List.mem_append.mp f.1 with m | m
    · exact List.mem_cons_of_mem _ (h.all i ⟨m,f.2⟩ e' k')
    · cases List.mem_singleton.mp m
      rw [k] at k'; cases k'; exact List.mem_cons_self
  · rcases List.mem_cons.mp (add.mem_iff.mp m) with rfl | m
    · exact ⟨id,⟨by simp,no',by rw [← a.defined]; exact un⟩,k⟩
    · obtain ⟨i,f,k⟩ := h.just e' m
      exact ⟨i,⟨by simp [f.1],f.2⟩,k⟩

theorem pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := PartialLoop.pushed _ h

theorem residual_err {T U E : Type} {f : core.convert.From U E} {r} {e : E} {b : core.result.Result T U}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T f r = ok b) (_ : r = .Err e) : ∀ x, b ≠ .Ok x := by
  subst_vars
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases same h
  exact fun _ => nofun

instance (a b : Entry) : Decidable (Below a b) := by unfold Below; infer_instance

theorem sorted_ok {f : Entry → Entry → Result Ordering} (is : ∀ a b, f a b = ord.cmp b a) {s t : Slice Entry} (h : bald_par.sort.unstable f s = ok t) :
    t.val.Perm s.val ∧ Up t.val.reverse := by
  have order : bald_par.sort.Order f s.val (fun a b => decide (Below b a)) := by
    refine ⟨fun a _ b _ => ?_,fun a _ b _ h => ?_,fun a _ b _ c _ h k => ?_⟩
    · obtain ⟨o,run,lt,_⟩ := cmp_is b a
      exact ⟨o,(is a b).trans run,by simpa using lt⟩
    · simpa using Below.not (by simpa using h)
    · simp only [decide_eq_false_iff_not] at *
      exact Below.trans k h
  obtain ⟨out,run,perm,up⟩ := ParLaws.unstable_ok order
  cases same (run.symm.trans h)
  refine ⟨perm,List.pairwise_reverse.mpr (up.imp fun h => ?_)⟩
  simpa using h

theorem roots_loop_ok (x : Answers) (of : x.Of di ci) {T I : Type} {inst : core.iter.traits.collect.IntoIterator T Std.Usize I} {it it' : I}
    {v w : alloc.vec.Vec Entry} {p p' : alloc.vec.Vec Std.Usize} {s t : bald_archive_extract.IdState} {d d' : D} {c c' : C}
    (h : bald_archive_extract.member_order.ScheduledMembers.add_roots_loop inst di ci it v p s d c = ok (.Ok (),w,p',t,d',c',it')) :
    ∃ ids new, Ends inst.iteratorInst.next it ids it' ∧ Asked s t ids ∧ News s ids (rootKey x) new ∧ w.val.Perm (v.val ++ new) ∧ Up w.val.reverse := by
  unfold bald_archive_extract.member_order.ScheduledMembers.add_roots_loop at h
  refine PartialLoop.returns_any
    (fun y : I × alloc.vec.Vec Entry × alloc.vec.Vec Std.Usize × bald_archive_extract.IdState × D × C =>
      ∃ seen new, (∀ ids it', Ends inst.iteratorInst.next y.1 ids it' → Ends inst.iteratorInst.next it (seen ++ ids) it') ∧ Asked s y.2.2.2.1 seen ∧ News s seen (rootKey x) new ∧ y.2.1.val.Perm (v.val ++ new))
    (fun r : core.result.Result Unit anyhow.Error × alloc.vec.Vec Entry × alloc.vec.Vec Std.Usize × bald_archive_extract.IdState × D × C × I =>
      r.1 = .Ok () → ∃ ids new, Ends inst.iteratorInst.next it ids r.2.2.2.2.2.2 ∧ Asked s r.2.2.2.1 ids ∧ News s ids (rootKey x) new ∧ r.2.1.val.Perm (v.val ++ new) ∧ Up r.2.1.val.reverse)
    ?_ ⟨[],[],fun _ _ h => h,.nil _,.nil _ _,by simp⟩ h rfl
  rintro ⟨i,v1,p1,s1,d1,c1⟩ out ⟨seen,new,all,ask,news,perm⟩ one
  dsimp only at one all ask news perm
  unfold bald_archive_extract.member_order.ScheduledMembers.add_roots_loop.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  cases o with
  | none =>
    obtain ⟨⟨sl,back⟩,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨sl1,sort,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨p1,up⟩ := sorted_ok (fun a b => by
      obtain ⟨o,run,_⟩ := cmp_is b a
      rw [show ord.cmp b a = ok o from run]
      show (do let (o,_) ← (do let o ← ord.cmp b a; ok (o,())); ok o) = ok o
      rw [run]; simp) sort
    intro _
    exact ⟨seen,new,by simpa using all _ _ (.done next),ask,news,p1.trans perm,up⟩
  | some id =>
    obtain ⟨⟨r,s2⟩,ref,one⟩ := bind_ok.mp one
    cases r with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same one
      exact fun h => absurd h (residual_err b rfl _)
    | Ok b =>
      obtain ⟨_,go,one⟩ := bind_ok.mp one
      cases same go
      have step ids it' (h : Ends inst.iteratorInst.next i' ids it') : Ends inst.iteratorInst.next it ((seen ++ [id]) ++ ids) it' := by simpa using all _ _ (.more next h)
      obtain ⟨ask',is⟩ := ask.snoc ref
      dsimp only at one
      split at one
      · rename_i fresh
        have no : isAsked s1 id.val = false := by simpa [is] using fresh
        obtain ⟨b1,def_,one⟩ := bind_ok.mp one
        have def_ : b1 = isDefined s2 id.val := is_defined_ok def_
        have same_ : isDefined s2 id.val = isDefined s1 id.val := (ask'.defined _).trans (ask.defined _).symm
        split at one
        · rename_i yes
          cases same one
          exact ⟨_,_,step,ask',news.same ask (.inr (.inl (by rw [← same_,← def_]; exact yes))),perm⟩
        · rename_i un
          obtain ⟨⟨o1,d2⟩,pick,one⟩ := bind_ok.mp one
          have pick := of.pick _ _ _ _ pick
          cases o1 with
          | none =>
            cases same one
            exact ⟨_,_,step,ask',news.same ask (.inr (.inr (by simp [rootKey,← pick]))),perm⟩
          | some m =>
            obtain ⟨⟨e,c2⟩,arr,one⟩ := bind_ok.mp one
            have arr := of.arrival _ _ _ _ _ arr
            obtain ⟨v2,push,one⟩ := bind_ok.mp one
            obtain ⟨p2,_,one⟩ := bind_ok.mp one
            cases same one
            have un : isDefined s1 id.val = false := by rw [← same_,← def_]; simpa using un
            refine ⟨_,_,step,ask',news.snoc ask no un (e := (e,0#usize,m.1,m.2,id)) (by simp [rootKey,← pick,← arr]) (.refl _),?_⟩
            have push := pushed push
            dsimp only at push ⊢
            rw [push]
            exact (perm.append_right _).trans (by simpa using (List.perm_append_comm (l₁ := new) (l₂ := [_])).append_left v.val)
      · rename_i old
        cases same one
        exact ⟨_,_,step,ask',news.same ask (.inl (by simpa [is] using old)),perm⟩

/-- A queue as the walk keeps it: a heap, and the list that the last names of the command line left. The least entry of a heap comes first,
and that of the list last. -/
structure Good (m : bald_archive_extract.member_order.ScheduledMembers) : Prop where
  heap : Up m.queue
  roots : Up m.roots.val.reverse

/-- All entries that wait. -/
def waits (m : bald_archive_extract.member_order.ScheduledMembers) : List Entry := m.queue ++ m.roots.val

/-- What a drained list gives goes into the heap. -/
theorem extend_ok {I : Type} {inst : core.iter.traits.collect.IntoIterator I (core.cmp.Reverse Entry) (core.iter.adapters.map.Map (List Entry) (Entry → Result Entry))} {m : I}
    {l : List Entry} {q g : List Entry} (into : ∀ i, inst.into_iter m = ok i → i.iter = l ∧ i.f = fun x => ok x)
    (next : ∀ i o i', inst.iteratorInst.next i = ok (o,i') → (i.f = fun x => ok x) → o = i.iter.head? ∧ i'.iter = i.iter.tail ∧ i'.f = i.f) (up : Up q)
    (h : alloc.collections.binary_heap.BinaryHeap.Insts.CoreIterTraitsCollectExtend.extend (A := alloc.alloc.Global) rev inst q m = ok g) :
    Up g ∧ g.Perm (q ++ l) := by
  unfold alloc.collections.binary_heap.BinaryHeap.Insts.CoreIterTraitsCollectExtend.extend at h
  obtain ⟨i,start,h⟩ := bind_ok.mp h
  obtain ⟨rfl,id_⟩ := into i start
  refine PartialLoop.returns_any
    (fun y : core.iter.adapters.map.Map (List Entry) (Entry → Result Entry) × List Entry => y.1.f = (fun x => ok x) ∧ Up y.2 ∧ (y.2 ++ y.1.iter).Perm (q ++ i.iter))
    (fun g : List Entry => Up g ∧ g.Perm (q ++ i.iter)) ?_ ⟨id_,up,.refl _⟩ h
  rintro ⟨i,h1⟩ out ⟨f,up,perm⟩ one
  dsimp only at one f up perm
  obtain ⟨⟨o,i'⟩,n,one⟩ := bind_ok.mp one
  obtain ⟨rfl,tail,f'⟩ := next _ _ _ n f
  cases e : i.iter with
  | nil =>
    rw [e] at one perm
    cases same one
    exact ⟨up,by simpa using perm⟩
  | cons x l =>
    rw [e] at one perm tail
    obtain ⟨h2,push,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨up',perm'⟩ := push_ok push
    refine ⟨f'.trans f,up',.trans ?_ perm⟩
    dsimp only
    rw [tail]
    exact (perm'.append_right _).trans (by simpa using List.perm_middle.symm)

theorem vec_ok {T : Type} {l : List T} {v : alloc.vec.Vec T} (h : bald_par.vec l = ok v) : v.val = l := by
  unfold bald_par.vec at h
  split at h
  · cases same h; simp
  · simp at h

theorem drain_all {T : Type} {v w : alloc.vec.Vec T} {d : List T}
    (h : alloc.vec.Vec.drain alloc.alloc.Global.Insts.CoreAllocAllocatorNightly (core.ops.range.BoundsRangeFull Std.Usize) v () = ok (d,w)) :
    d = v.val ∧ w.val = [] := by
  unfold alloc.vec.Vec.drain at h
  simp only [core.ops.range.BoundsRangeFull,core.ops.range.BoundsRangeFull.start_bound,core.ops.range.BoundsRangeFull.end_bound,Std.bind_ok] at h
  split at h
  · obtain ⟨r,rest,h⟩ := bind_ok.mp h
    cases same h
    exact ⟨by simp,by simpa using vec_ok rest⟩
  · simp at h

theorem add_roots_pulled {T I : Type} {inst : core.iter.traits.collect.IntoIterator T Std.Usize I} {it : T} {it' : I}
    {m n : bald_archive_extract.member_order.ScheduledMembers} {s t : bald_archive_extract.IdState} {d d' : D} {c c' : C} {b}
    (h : bald_archive_extract.member_order.ScheduledMembers.add_roots inst di ci m s it d c = ok (b,n,t,d',c',it')) : n.pulled = m.pulled := by
  unfold bald_archive_extract.member_order.ScheduledMembers.add_roots at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases same h; rfl

/-- **`add_roots`** puts an entry for each new name in the queue. -/
theorem add_roots_ok (x : Answers) (of : x.Of di ci) {T I : Type} {inst : core.iter.traits.collect.IntoIterator T Std.Usize I} {it : T} {it' : I}
    {m n : bald_archive_extract.member_order.ScheduledMembers} {s t : bald_archive_extract.IdState} {d d' : D} {c c' : C} (good : Good m)
    (h : bald_archive_extract.member_order.ScheduledMembers.add_roots inst di ci m s it d c = ok (.Ok (),n,t,d',c',it')) :
    ∃ i ids new, inst.into_iter it = ok i ∧ Ends inst.iteratorInst.next i ids it' ∧ Asked s t ids ∧ News s ids (rootKey x) new ∧ (waits n).Perm (waits m ++ new) ∧ Good n ∧
      n.pulled = m.pulled := by
  unfold bald_archive_extract.member_order.ScheduledMembers.add_roots at h
  obtain ⟨⟨dr,v⟩,drain,h⟩ := bind_ok.mp h
  obtain ⟨mp,map,h⟩ := bind_ok.mp h
  obtain ⟨g,ext,h⟩ := bind_ok.mp h
  obtain ⟨i,into,h⟩ := bind_ok.mp h
  obtain ⟨⟨r,w,p,t1,d1,c1,i1⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨ids,new,ends_,ask,news,perm,up⟩ := roots_loop_ok x of ran
  obtain ⟨all,none_⟩ := drain_all drain
  cases same map
  have extend := fun a b => extend_ok (l := m.roots.val) a b good.heap ext
  obtain ⟨up',perm'⟩ := extend (fun i h => by cases same h; exact ⟨all,rfl⟩) (fun i o i' h f => by
    simp only [core.iter.traits.collect.IntoIterator.Blanket,core.iter.traits.iterator.IteratorMap,core.iter.adapters.map.Map.next,
      alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,P.Insts.CoreOpsFunctionFnMutTupleTReverse.call_mut,Std.bind_ok] at h
    cases e : (i.iter : List Entry) with
    | nil => rw [e] at h; cases same h; exact ⟨rfl,rfl,rfl⟩
    | cons y l =>
      rw [e] at h
      simp only [List.head?_cons,List.tail_cons,f,Std.bind_ok] at h
      cases same h; exact ⟨rfl,rfl,f.symm⟩)
  refine ⟨i,ids,new,into,ends_,ask,news,?_,⟨up',up⟩,rfl⟩
  simp only [none_,List.nil_append] at perm
  exact (perm'.append perm)

end PeScanRust
