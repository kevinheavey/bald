import PeQueueLevel
import PeQueueMany
import PeQueueFile

/-! Bald reads many files together (`take_turns`), and what it knows and queues then is what reading them one by one gives. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open PeLevelRust hiding define_ok names_ok note_ok turn_ok
open PeQueue (State works)
open PeLevel (Before Fetch Taken Names)
open bald_pe_extract_level.providers (Providers)

instance (a b : Nat × Nat) : Decidable (Before a b) := by unfold Before; infer_instance

/-- A file as it was read, what of it is new, and the name that it was loaded for. -/
abbrev Read := bald_pe_extract_steps.Parsed × Option bald_pe_extract_fresh.Fresh × Option Std.Usize

/-- What a file says to do. -/
def Read.reads (x : Read) : PeQueue.Reads := readsOf x.1 x.2.1

/-- A file does more than defining and referring to names. -/
def Read.more (x : Read) : Bool := !(x.1.libraries.val.isEmpty && x.1.alternates.val.isEmpty && x.1.suppresses.val.isEmpty)

/-- **`turn`** -/
theorem turn_is {p : bald_pe_extract_steps.Parsed} {fresh : Option bald_pe_extract_fresh.Fresh} {reason} {t} (h : bald_pe_extract_queue.turn p.symbols fresh reason = ok t) :
    doesOf t = (readsOf p fresh).raws := by
  unfold bald_pe_extract_queue.turn at h
  obtain ⟨w,weak,h⟩ := bind_ok.mp h
  have weak := weak_ok weak
  unfold names at weak
  cases fresh with
  | none =>
    cases same h
    simp only [doesOf,namesOf,readsOf,PeQueue.Reads.raws,deref_val,weak,names]
  | some f =>
    cases same h
    simp only [doesOf,namesOf,readsOf,PeQueue.Reads.raws,deref_val,weak,names]

variable {T : Type} {fn : core.ops.function.Fn T Std.Usize Read} {parse : T}

/-- The files that `parse` gives. -/
def Given (fn : core.ops.function.Fn T Std.Usize Read) (parse : T) (count : Nat) (xs : List Read) : Prop :=
  xs.length = count ∧ ∀ (i : Std.Usize) (lt : i.val < xs.length), fn.call parse i = ok xs[i.val]

theorem fetch_ok {spot} {q r : Queue} {u : State} {id : Std.Usize} {m : Std.Usize × Std.U64} (h : Queue.fetch q id m = ok r) (shows : Shows spot q u) :
    Shows spot r (u.put [.member (plainly m) id.val]) := by
  unfold Queue.fetch at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,push,h⟩ := bind_ok.mp h
  cases same push
  cases same h
  exact ⟨shows.defined,shows.needed,shows.provider,shows.settled,push_ shows.queue (.member m id),shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩

theorem lt_before {a b : Std.U32 × Std.U32} {x : Bool} (h : core.tuple.PartialOrdPair.lt core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 a b = ok x) :
    x = decide (Before (a.1.val,a.2.val) (b.1.val,b.2.val)) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  simp only [core.tuple.PartialOrdPair.lt,liftFun2,core.cmp.impls.PartialOrdU32.partial_cmp,core.cmp.impls.PartialOrdU32.lt] at h
  unfold Before
  dsimp only
  rcases Nat.lt_trichotomy a1.val b1.val with e | e | e
  · simp [Nat.compare_eq_lt.mpr e] at h
    simp [← h,e]
  · rw [e,Nat.compare_eq_eq.mpr rfl] at h
    simp at h
    simp [← h,e]
  · simp [Nat.compare_eq_gt.mpr e] at h
    simp [← h,show ¬a1.val < b1.val by omega,show ¬a1.val = b1.val by omega]

abbrev Fetched := (Std.U32 × Std.U32) × Std.Usize × (Std.Usize × Std.U64)

theorem getElem_slice {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {o} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v.deref i = ok o) : o = v.val[i.val]? := by
  have := same h
  rw [← this]
  simp [deref_val]

/-- The fetches before the end of a file's turn. -/
theorem before_ok {spot} {v : alloc.vec.Vec Fetched} {end_ : Std.U32 × Std.U32} {q r : Queue} {next next' : Std.Usize} {u : State}
    (h : take_turns_loop2_loop0 q.tasks q.selection q.single q.patience v next end_ = ok (r.tasks,r.selection,r.single,r.patience,next')) (shows : Shows spot q u) :
    let todo := (v.val.drop next.val).map fetchOf
    let in_ := fun f : Fetch => decide (Before f.1 (end_.1.val,end_.2.val))
    Shows spot r (u.put (works ((todo.takeWhile in_).map (·.2)))) ∧ (v.val.drop next'.val).map fetchOf = todo.dropWhile in_ := by
  unfold take_turns_loop2_loop0 at h
  dsimp only
  generalize hin : (fun f : Fetch => decide (Before f.1 (end_.1.val,end_.2.val))) = in_
  generalize htodo : (v.val.drop next.val).map fetchOf = todo
  refine PartialLoop.returns (fun x => ∃ done_ : List Fetch, (∀ f ∈ done_, in_ f = true) ∧ todo = done_ ++ (v.val.drop x.2.2.2.2.val).map fetchOf ∧
      Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩ (u.put (works (done_.map (·.2)))))
    (fun x => Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩ (u.put (works ((todo.takeWhile in_).map (·.2)))) ∧ (v.val.drop x.2.2.2.2.val).map fetchOf = todo.dropWhile in_)
    ?_ ?_ h
  rotate_left
  · exact ⟨[],by simp,htodo.symm,by simpa [State.put,works] using shows⟩
  rintro ⟨vd,s,a,b,n⟩ r ⟨done_,all,cut,here⟩ run
  dsimp only at run cut here
  unfold take_turns_loop2_loop0.body at run
  obtain ⟨o,get,run⟩ := bind_ok.mp run
  have get := getElem_slice get
  cases o with
  | none =>
    cases same run
    have nil : (v.val.drop n.val).map fetchOf = [] := by rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp get.symm)]; rfl
    dsimp only
    rw [nil,List.append_nil] at cut
    have a := List.takeWhile_append_of_pos (l₂ := []) all
    have b := List.dropWhile_append_of_pos (l₂ := []) all
    simp only [List.append_nil,List.takeWhile_nil,List.dropWhile_nil] at a b
    rw [nil,cut,a,b]
    exact ⟨here,rfl⟩
  | some t =>
    obtain ⟨place,id,m⟩ := t
    dsimp only at run
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp get.symm
    have front : (v.val.drop n.val).map fetchOf = fetchOf (place,id,m) :: (v.val.drop (n.val+1)).map fetchOf := by
      rw [List.drop_eq_getElem_cons lt,at_]; rfl
    obtain ⟨b1,less,run⟩ := bind_ok.mp run
    have less := lt_before less
    split at run
    · rename_i yes
      obtain ⟨q1,fetch,run⟩ := bind_ok.mp run
      have shows1 := fetch_ok fetch here
      obtain ⟨n1,add,run⟩ := bind_ok.mp run
      have add : n1.val = n.val + 1 := by
        have := v.property
        have big : Std.Usize.max < 2^System.Platform.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
        first
        | exact add_checked add
        | (cases same add
           refine (UScalar.wrapping_add_val_eq ..).trans ?_
           refine Nat.mod_eq_of_lt ?_
           have : (1#usize : Std.Usize).val = 1 := rfl
           rw [UScalar.size_def]
           simp only [UScalarTy.numBits]
           omega)
      cases same run
      refine ⟨done_ ++ [fetchOf (place,id,m)],fun f fm => ?_,?_,?_⟩
      · rcases List.mem_append.mp fm with fm | fm
        · exact all f fm
        · simp only [List.mem_singleton] at fm
          subst fm hin
          exact less.symm.trans yes
      · dsimp only; rw [cut,front,add]; simp
      · have : u.put (works ((done_ ++ [fetchOf (place,id,m)]).map (·.2))) = (u.put (works (done_.map (·.2)))).put [.member (plainly m) id.val] := by
          rw [PeQueue.put_put]; simp [works,fetchOf,plainly]
        rw [this]; exact shows1
    · rename_i no
      cases same run
      have stop : in_ (fetchOf (place,id,m)) = false := by subst hin; exact less.symm.trans (by simpa using no)
      dsimp only
      rw [front] at cut
      rw [cut,List.takeWhile_append_of_pos all,List.dropWhile_append_of_pos all,front]
      simp only [List.takeWhile_cons,List.dropWhile_cons,stop,Bool.false_eq_true,ite_false,List.append_nil]
      exact ⟨here,trivial⟩

/-- Where Bald is after some files: `pend` are fetches that it has not queued yet. -/
structure Midway (spot : Place) (P : Nat → Option (Nat × Nat)) (g' : Names) (s0 : State) (v : alloc.vec.Vec Fetched) (ends : List (Nat × Nat))
    (done_ todo : List Read) (pend rest : List Fetch) (u si : State) (q : Queue) (next : Std.Usize) : Prop where
  taken : Taken P (PeLevel.known si) (todo.map fun x => x.reads.raws) ends rest g'
  left : (v.val.drop next.val).map fetchOf = pend ++ rest
  shows : Shows spot q u
  is : u.put (works (pend.map (·.2))) = si.told g'
  at_ : si = (done_.map Read.reads).foldl State.take s0
  provider : si.provider = P
  early : ∀ f ∈ pend, ∀ e ∈ ends, Before f.1 e

theorem before_trans {a b c : Nat × Nat} (h : Before a b) (k : Before b c) : Before a c := by unfold Before at *; omega

/-- After one more file. -/
theorem Midway.step {spot} {P} {g'} {s0 : State} {v : alloc.vec.Vec Fetched} {end_ ends} {done_ todo : List Read} {pend rest} {u si : State} {q q' : Queue} {next next' : Std.Usize} {e : Std.U32 × Std.U32}
    (h : Midway spot P g' s0 v (end_::ends) done_ todo pend rest u si q next) (e_ : (e.1.val,e.2.val) = end_)
    (spelt : ∀ x ∈ todo, ∀ y ∈ x.1.alternates.val, y.1.val.map (·.val) = spot.key y.2.1.val) :
    ∃ x todo', todo = x::todo' ∧
      ((x.more = false ∧ q' = q ∧ next' = next) ∨
        (∃ q1 : Queue, take_turns_loop2_loop0 q.tasks q.selection q.single q.patience v next e = ok (q1.tasks,q1.selection,q1.single,q1.patience,next') ∧ Queue.add_directives q1 x.1 = ok q') →
      ∃ pend' rest' u' si', Midway spot P g' s0 v ends (done_ ++ [x]) todo' pend' rest' u' si' q' next') := by
  obtain ⟨taken,left_,shows,is,at_,provider,early⟩ := h
  cases todo with
  | nil => cases taken
  | cons x todo =>
    refine ⟨x,todo,rfl,fun how => ?_⟩
    subst e_
    simp only [List.map_cons] at taken
    cases taken with
    | @cons _ _ _ _ _ fs rest _ gets before after order nxt =>
    have known_ := PeQueue.take_known si x.reads
    rw [provider] at known_
    have told_ := PeQueue.told_take g' si x.reads
    rw [provider,← is,PeQueue.put_put,← gets] at told_
    have joined : works (pend.map (·.2)) ++ works (fs.map (·.2)) = works ((pend ++ fs).map (·.2)) := by simp [works]
    rw [joined] at told_
    have at' : si.take x.reads = ((done_ ++ [x]).map Read.reads).foldl State.take s0 := by rw [at_]; simp
    rcases how with ⟨no,rfl,rfl⟩ | ⟨q1,ran,dirs⟩
    · refine ⟨pend ++ fs,rest,u,si.take x.reads,by rw [known_.1]; exact nxt,by rw [left_,List.append_assoc],shows,?_,at',known_.2,fun f m e' me => ?_⟩
      · rw [told_]
        simp only [Read.more,Bool.not_eq_false',Bool.and_eq_true,List.isEmpty_iff] at no
        obtain ⟨⟨a,b⟩,c⟩ := no
        exact (PeQueue.rest_none (r := x.reads) (by simp [Read.reads,readsOf,a,names]) (by simp [Read.reads,readsOf,c,names]) (by simp [Read.reads,readsOf,b,pairs]) _).symm
      · rcases List.mem_append.mp m with m | m
        · exact early f m e' (List.mem_cons_of_mem _ me)
        · exact before_trans (before f m) (order e' me)
    · obtain ⟨shows1,left1⟩ := before_ok ran shows
      rw [left_] at shows1 left1
      have front : ∀ f ∈ pend ++ fs, decide (Before f.1 (e.1.val,e.2.val)) = true := by
        intro f m
        simp only [decide_eq_true_eq]
        rcases List.mem_append.mp m with m | m
        · exact early f m _ List.mem_cons_self
        · exact before f m
      have back : rest.takeWhile (fun f : Fetch => decide (Before f.1 (e.1.val,e.2.val))) = [] ∧ rest.dropWhile (fun f : Fetch => decide (Before f.1 (e.1.val,e.2.val))) = rest := by
        cases rest with
        | nil => exact ⟨rfl,rfl⟩
        | cons f _ => simp [after f List.mem_cons_self]
      rw [← List.append_assoc,List.takeWhile_append_of_pos front,back.1,List.append_nil] at shows1
      rw [← List.append_assoc,List.dropWhile_append_of_pos front,back.2] at left1
      have shows2 := directives_ok dirs (spelt x List.mem_cons_self) shows1
      refine ⟨[],rest,_,si.take x.reads,by rw [known_.1]; exact nxt,left1,shows2,?_,at',known_.2,by simp⟩
      rw [told_]
      simp only [List.map_nil,works,State.put,List.append_nil]
      rfl

/-- What is left to fetch at the end. -/
theorem last_ok {spot} {s4 : Slice Fetched} {q r : Queue} {u : State} (h : take_turns_loop3 ⟨s4,0⟩ q.tasks q.selection q.single q.patience = ok (r.tasks,r.selection,r.single,r.patience))
    (shows : Shows spot q u) : Shows spot r (u.put (works ((s4.val.map fetchOf).map (·.2)))) := by
  unfold take_turns_loop3 at h
  refine ForLoops.over (rem := ForLoops.left)
    (inv := fun seen x => Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ (u.put (works ((seen.map fetchOf).map (·.2)))))
    (post := fun x => Shows spot ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ (u.put (works ((s4.val.map fetchOf).map (·.2))))) h (by simpa [State.put,works] using shows) ?_
  rintro seen jt ⟨vd,s,a,b⟩ r cut here run
  unfold take_turns_loop3.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => by simpa [ForLoops.left] using x⟩
  | some t =>
    obtain ⟨place,id,m⟩ := t
    obtain ⟨q1,fetch,run⟩ := bind_ok.mp run
    cases same run
    refine ⟨_,next,?_⟩
    have := fetch_ok fetch here
    rw [PeQueue.put_put] at this
    simpa [works,fetchOf,plainly] using this

/-- All files, each with its fetches and what else it does. -/
theorem ends_ok {spot} {P} {g'} {s0 : State} {v : alloc.vec.Vec Fetched} {more : alloc.vec.Vec Bool} {ends : Slice (Std.U32 × Std.U32)} {xs : List Read} {count : Nat}
    (given : Given fn parse count xs) (more_ : more.val = xs.map Read.more)
    (spelt : ∀ x ∈ xs, ∀ y ∈ x.1.alternates.val, y.1.val.map (·.val) = spot.key y.2.1.val) {rest : List Fetch} {u : State} {q r : Queue} {next' : Std.Usize}
    (h : take_turns_loop2 fn ⟨⟨ends,0⟩,0#usize⟩ q.tasks q.selection q.single q.patience parse more v 0#usize = ok (r.tasks,r.selection,r.single,r.patience,next'))
    (start : Midway spot P g' s0 v (ends.val.map fun e => (e.1.val,e.2.val)) [] xs [] rest u s0 q 0#usize) :
    ∃ pend rest u si, Midway spot P g' s0 v [] xs [] pend rest u si r next' := by
  unfold take_turns_loop2 at h
  have whole : ForLoops.numbered (⟨⟨ends,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.U32 × Std.U32))) = ends.val.zipIdx := by
    simp [ForLoops.numbered,ForLoops.left]
  have zipped : ∀ k, (ends.val.zipIdx.drop k).map (fun x => (x.1.1.val,x.1.2.val)) = (ends.val.map fun e => (e.1.val,e.2.val)).drop k := by
    intro k
    rw [List.map_drop]
    congr 1
    have : (fun x : (Std.U32 × Std.U32) × Nat => (x.1.1.val,x.1.2.val)) = (fun e : Std.U32 × Std.U32 => (e.1.val,e.2.val)) ∘ Prod.fst := rfl
    rw [this,← List.map_map,List.zipIdx_map_fst]
  refine ForLoops.over (rem := ForLoops.numbered)
    (inv := fun seen x => ∃ done_ todo pend rest u si, xs = done_ ++ todo ∧ done_.length = seen.length ∧
      Midway spot P g' s0 v ((ends.val.map fun e => (e.1.val,e.2.val)).drop seen.length) done_ todo pend rest u si ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩ x.2.2.2.2)
    (post := fun x => ∃ pend rest u si, Midway spot P g' s0 v [] xs [] pend rest u si ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩ x.2.2.2.2) h
    ⟨[],xs,[],rest,u,s0,rfl,rfl,by simpa using start⟩ ?_
  rintro seen jt ⟨vd,s,a,b,n⟩ r cut ⟨done_,todo,pend,rest,u,si,all,len,mid⟩ run
  unfold take_turns_loop2.body at run
  obtain ⟨⟨o,it'⟩,nxt,run⟩ := bind_ok.mp run
  have nxt := ForLoops.reads_numbered _ _ _ nxt
  cases o with
  | none =>
    cases same run
    refine ⟨nxt,fun ⟨done_,todo,pend,rest,u,si,all,len,mid⟩ => ?_⟩
    rw [whole,List.length_zipIdx,List.drop_eq_nil_of_le (by simp)] at mid
    have : todo = [] := by
      have := mid.taken
      cases todo with
      | nil => rfl
      | cons => cases this
    subst this
    rw [List.append_nil] at all
    subst all
    exact ⟨pend,rest,u,si,mid⟩
  | some x =>
    obtain ⟨at_,e⟩ := x
    dsimp only at run nxt mid
    rw [whole] at cut
    have rem : ends.val.zipIdx.drop seen.length = (e,at_.val) :: ForLoops.numbered it' := by rw [cut,nxt]; simp
    have place : at_.val = seen.length := by
      have := congrArg (·[0]?) rem
      simp only [List.getElem?_drop,List.getElem?_cons_zero,List.getElem?_zipIdx,Nat.add_zero,Nat.zero_add] at this
      obtain ⟨_,_,this⟩ := Option.map_eq_some_iff.mp this
      exact (Prod.mk.inj this).2.symm
    have ends_ : (ends.val.map fun e => (e.1.val,e.2.val)).drop seen.length = (e.1.val,e.2.val) :: (ends.val.map fun e => (e.1.val,e.2.val)).drop (seen.length+1) := by
      rw [← zipped,← zipped,← List.drop_drop,rem]; rfl
    rw [ends_] at mid
    obtain ⟨flag,look,run⟩ := bind_ok.mp run
    have look := index_vec look
    have inside : ∀ x todo', todo = x::todo' → at_.val < xs.length ∧ xs[at_.val]? = some x := by
      rintro x todo' rfl
      rw [all,place,← len]
      simp
    split at run
    · rename_i yes
      obtain ⟨⟨vd1,s1,a1,b1,n1⟩,ran,run⟩ := bind_ok.mp run
      obtain ⟨⟨p1,p2,p3⟩,call,run⟩ := bind_ok.mp run
      obtain ⟨q1,dirs,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨x,todo',is,go⟩ := mid.step (next' := n1) (q' := q1) rfl fun x m => spelt x (by rw [all]; exact List.mem_append_right _ m)
      obtain ⟨lt,item⟩ := inside x todo' is
      have : (p1,p2,p3) = x := by
        rw [given.2 at_ lt] at call
        have := same call
        rw [← this]
        exact (List.getElem?_eq_some_iff.mp item).2
      obtain ⟨pend',rest',u',si',mid'⟩ := go (.inr ⟨⟨vd1,s1,a1,b1⟩,ran,by rw [← this]; exact dirs⟩)
      exact ⟨_,nxt,done_ ++ [x],todo',pend',rest',u',si',by rw [all,is]; simp,by simp [len],by simpa using mid'⟩
    · rename_i no
      cases same run
      obtain ⟨x,todo',is,go⟩ := mid.step (next' := n) (q' := ⟨vd,s,a,b⟩) rfl fun x m => spelt x (by rw [all]; exact List.mem_append_right _ m)
      obtain ⟨lt,item⟩ := inside x todo' is
      have : x.more = false := by
        rw [more_,List.getElem?_map,item] at look
        simp only [Option.map_some,Option.some.injEq] at look
        rw [look]; simpa using no
      obtain ⟨pend',rest',u',si',mid'⟩ := go (.inl ⟨this,rfl,rfl⟩)
      exact ⟨_,nxt,done_ ++ [x],todo',pend',rest',u',si',by rw [all,is]; simp,by simp [len],by simpa using mid'⟩

theorem empty_ok {α : Type} {v : alloc.vec.Vec α} {b : Bool} (h : alloc.vec.Vec.is_empty v = ok b) : b = v.val.isEmpty := by
  unfold alloc.vec.Vec.is_empty at h
  rw [← same h]
  cases e : v.val <;> simp [e]

/-- What is listed of the files before the workers start. -/
theorem listed_ok {_par : bald_par.Par} {count : Std.Usize} {xs : List Read} (given : Given fn parse count.val xs) {listed : alloc.vec.Vec (bald_pe_extract_level.Turn × Bool)}
    (h : bald_par.each (take_turns.closure.Insts.CoreOpsFunctionFnTupleUsizePairTurnBool.call fn parse) (rayon.range.IterUsize.items ⟨0#usize,count⟩) = ok listed.val) :
    listed.val.map (fun x => doesOf x.1) = xs.map (fun x => x.reads.raws) ∧ listed.val.map (·.2) = xs.map Read.more := by
  have calls := each_all h
  have size : (rayon.range.IterUsize.items ⟨0#usize,count⟩).length = count.val := by simp [rayon.range.IterUsize.items]
  have len : listed.val.length = xs.length := by rw [← calls.length_eq,size,given.1]
  have one : ∀ i (a : i < listed.val.length) (b : i < xs.length), doesOf listed.val[i].1 = xs[i].reads.raws ∧ listed.val[i].2 = xs[i].more := by
    intro i a b
    have c : i < (rayon.range.IterUsize.items ⟨0#usize,count⟩).length := by rw [size,← given.1]; exact b
    have call := (List.forall₂_iff_get.mp calls).2 i c a
    simp only [List.get_eq_getElem] at call
    generalize hk : (rayon.range.IterUsize.items ⟨0#usize,count⟩)[i] = k at call
    have k_ : k.val = i := by
      rw [← hk]; simp [rayon.range.IterUsize.items]
    have parsed := given.2 k (by omega)
    unfold take_turns.closure.Insts.CoreOpsFunctionFnTupleUsizePairTurnBool.call at call
    rw [parsed] at call
    subst k_
    generalize xs[k.val] = x at call ⊢
    obtain ⟨p,fresh,reason⟩ := x
    obtain ⟨_,c,call⟩ := bind_ok.mp call
    cases same c
    obtain ⟨b0,c,call⟩ := bind_ok.mp call
    have b0_ := empty_ok c
    obtain ⟨b1,c1,call⟩ := bind_ok.mp call
    have b1_ : b1 = (p.libraries.val.isEmpty && p.alternates.val.isEmpty && p.suppresses.val.isEmpty) := by
      split at c1
      · rename_i yes
        obtain ⟨b2,c2,c1⟩ := bind_ok.mp c1
        have b2_ := empty_ok c2
        rw [← b0_,yes,← b2_]
        split at c1
        · rename_i yes; rw [yes,empty_ok c1]; rfl
        · rename_i no; cases same c1; simp [no]
      · rename_i no; cases same c1; rw [← b0_]; simp [no]
    obtain ⟨as_,c,call⟩ := bind_ok.mp call
    cases same c
    obtain ⟨t,turn,call⟩ := bind_ok.mp call
    generalize listed.val[k.val] = y at call ⊢
    cases same call
    refine ⟨turn_is turn,?_⟩
    change decide (¬b1 = true) = !(p.libraries.val.isEmpty && p.alternates.val.isEmpty && p.suppresses.val.isEmpty)
    rw [← b1_]
    cases b1 <;> rfl
  constructor <;> refine List.ext_getElem (by simp [len]) fun i a b => ?_ <;> simp only [List.getElem_map]
  · exact (one i (by simpa using a) (by simpa using b)).1
  · exact (one i (by simpa using a) (by simpa using b)).2

/-- **`take_turns`**: Bald knows and queues what reading the files one by one gives. -/
theorem take_turns_ok (wide : System.Platform.numBits = 64) {spot} {q r : Queue} {par} {count : Std.Usize} {repeats : Slice (Std.Usize × Std.Usize)} {suspects}
    (h : take_turns fn q par count parse repeats = ok (suspects,r)) {xs : List Read} (given : Given fn parse count.val xs)
    (spelt : ∀ x ∈ xs, ∀ y ∈ x.1.alternates.val, y.1.val.map (·.val) = spot.key y.2.1.val) {s : State} (shows : Shows spot q s) :
    Shows spot r ((xs.map Read.reads).foldl State.take s) := by
  unfold take_turns at h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨listed,collected,h⟩ := bind_ok.mp h
  have gives : ParLaws.Gives (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator (rayon.range.Iter.Insts.RayonIterIndexedParallelIterator Usize.Insts.RayonRangePrivateIndexedRangeInteger))
      ⟨⟨par,⟨0#usize,count⟩⟩⟩ (rayon.range.IterUsize.items ⟨0#usize,count⟩) := ParLaws.gives_numbers par _
  obtain ⟨turns_,more_⟩ := listed_ok (_par := par) given (ParLaws.collect_map gives _ _ collected)
  obtain ⟨it0,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨turns,more⟩,split_,h⟩ := bind_ok.mp h
  have split_ : turns.val = listed.val.map (·.1) ∧ more.val = listed.val.map (·.2) := by
    unfold take_turns_loop0 at split_
    refine ForLoops.over (rem := fun v : alloc.vec.into_iter.IntoIter (bald_pe_extract_level.Turn × Bool) => alloc.vec.Vec.val v)
      (inv := fun seen x => x.1.val = seen.map (·.1) ∧ x.2.val = seen.map (·.2)) (post := fun x => x.1.val = listed.val.map (·.1) ∧ x.2.val = listed.val.map (·.2)) split_ ⟨rfl,rfl⟩ ?_
    rintro seen jt ⟨a,b⟩ r cut ⟨here,there⟩ run
    unfold take_turns_loop0.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads_vec _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => x⟩
    | some t =>
      obtain ⟨t,d⟩ := t
      obtain ⟨a',one,run⟩ := bind_ok.mp run
      obtain ⟨b',two,run⟩ := bind_ok.mp run
      cases same run
      dsimp only at here there ⊢
      exact ⟨_,next,by rw [PartialLoop.pushed _ one,here]; simp,by rw [PartialLoop.pushed _ two,there]; simp⟩
  obtain ⟨⟨found,state,lazy⟩,taken,h⟩ := bind_ok.mp h
  obtain ⟨g',knows,offered,taken⟩ := take_ok wide taken (g := PeLevel.known s) ⟨shows.defined,shows.needed,shows.settled,shows.sound⟩
  have provider : offers q.selection.lazy = s.provider := funext fun id => (shows.provider id).symm
  rw [provider,deref_val,split_.1,List.map_map] at taken
  have : (doesOf ∘ fun x : bald_pe_extract_level.Turn × Bool => x.1) = fun x => doesOf x.1 := rfl
  rw [this,turns_] at taken
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  obtain ⟨state1,claimed,h⟩ := bind_ok.mp h
  have claimed : state1.bits = state.bits := by
    unfold take_turns_loop1 at claimed
    refine PartialLoop.returns (fun x => x.2.bits = state.bits) (fun x => x.bits = state.bits) ?_ rfl claimed
    rintro ⟨jt,t⟩ r here run
    unfold take_turns_loop1.body at run
    obtain ⟨⟨o,it'⟩,_,run⟩ := bind_ok.mp run
    cases o with
    | none => cases same run; exact here
    | some id =>
      obtain ⟨t',claim,run⟩ := bind_ok.mp run
      cases same run
      unfold bald_archive_extract.IdState.claim at claim
      obtain ⟨_,_,claim⟩ := bind_ok.mp claim
      cases same claim
      exact here
  obtain ⟨missed,_,h⟩ := bind_ok.mp h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨vd,s3,i2,i3,next⟩,ran,h⟩ := bind_ok.mp h
  have start : Shows spot ⟨q.tasks,{q.selection with state := state1, lazy, missed},q.single,q.patience⟩ (s.told g') :=
    ⟨by dsimp only; rw [claimed]; exact knows.defined,by dsimp only; rw [claimed]; exact knows.needed,fun id => (shows.provider id).trans (offered id).symm,knows.settled,shows.queue,shows.read,
      knows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
  obtain ⟨pend,rest,u,si,mid⟩ := ends_ok (q := ⟨q.tasks,{q.selection with state := state1, lazy, missed},q.single,q.patience⟩) (r := ⟨vd,s3,i2,i3⟩) (P := s.provider) (g' := g') (s0 := s) (u := s.told g')
    (rest := found.fetches.val.map fetchOf) given (split_.2.trans more_) spelt ran
    ⟨by rw [deref_val]; exact taken,by simp,start,by simp [State.put,works],rfl,rfl,by simp⟩
  obtain ⟨s4,tail,h⟩ := bind_ok.mp h
  have tail : s4.val = found.fetches.val.drop next.val := by
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at tail
    split at tail
    · cases same tail; exact Slice.from_val _ _
    · simp at tail
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨vd1,s5,i4,i5⟩,ended,h⟩ := bind_ok.mp h
  cases same h
  have final := last_ok (q := ⟨vd,s3,i2,i3⟩) (r := ⟨vd1,s5,i4,i5⟩) ended mid.shows
  rw [tail,mid.left] at final
  have finished := mid.taken
  simp only [List.map_nil] at finished
  obtain ⟨rfl,known_⟩ : rest = [] ∧ PeLevel.known si = g' := by
    generalize PeLevel.known si = g at finished
    cases finished; exact ⟨rfl,rfl⟩
  rw [List.append_nil,mid.is,← known_] at final
  rw [← mid.at_]
  exact final
#print axioms take_turns_ok

end PeQueueRust
