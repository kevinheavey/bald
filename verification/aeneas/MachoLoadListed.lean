import MachoLoads

/-! `bald_macho_driver_selection::ordered::extract` loads the files of a command line on which objects can follow archives. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open CoreLink (Pool)
namespace MachoLoadListed
open MachoLoading (World Task mark go_step)
open MachoLoadNames MachoLoads
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {w : World} {names files : Nat} {s : MachoLoading.State} {left : Pool Task} {L : Type}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}

abbrev names_ : bald_macho_driver_selection.Names ordered.Listed := ordered.Listed.Insts.Bald_macho_driver_selectionNames

/-- The names stand for `s`. -/
structure Means (w : World) (names files : Nat) (n : ordered.Listed) (s : MachoLoading.State) (left : Pool Task) : Prop where
  holds : Holds w names files s left n.known
  registered : Flags n.registered names s.registered
  wanted : Flags n.wanted names s.wanted

/-- What a request for a name does. -/
def Asked (w : World) (files : Nat) (ms : List Nat) (left : Pool Task) : Option Std.Usize → Prop
  | none => left.take ms = (left,[])
  | some m => m.val < files ∧ (left.take ms).2 = w.work m.val ∧ left.work? m.val = some (w.work m.val) ∧ (left.take ms).1.work? m.val = none

theorem pulled {n : Known} (h : Holds w names files s left n) {id : Std.Usize} (lt : id.val < names) :
    ∃ o n', Known.pull n id = ok (o,n') ∧ Holds w names files s (left.take (w.asks s id.val)).1 n' ∧ Asked w files (w.asks s id.val) left o := by
  obtain ⟨o,n',run,hold,found⟩ := pull_is h lt
  refine ⟨o,n',run,hold,?_⟩
  match o with
  | none => exact found.1
  | some m =>
    obtain ⟨small,asks,there⟩ := found
    refine ⟨small,?_,there,?_⟩
    · rw [asks,Pool.take]; simp only [there]; simp [Pool.take]
    · rw [asks,Pool.take]; simp only [there]; simp [Pool.take,Pool.work?_taken]

theorem lawful : Lawful names_ w names files (Means w names files) where
  define {T J} many {n s left} m {t it ids} h into read are small := by
    obtain ⟨v,go,flags⟩ := define_loop_is (many := many) read h.holds.defined small
    refine ⟨{ n with known := { n.known with defined := v } },?_,⟨h.holds.count,h.holds.definers,h.holds.able,?_,h.holds.pulled,h.holds.work⟩,h.registered,h.wanted⟩
    · simp only [ordered.Listed.Insts.Bald_macho_driver_selectionNames.define,Known.define,into,go,lift,bind_ok,bind_tc_ok]
    · exact flags.same fun i _ => by simp only [World.step,are]
  refer {n s left id} h lt := by
    obtain ⟨x,put,flags⟩ := h.wanted.put lt
    have get := h.registered.get lt
    by_cases on : s.registered id.val = true
    · obtain ⟨o,n',run,hold,found⟩ := pulled h.holds lt
      refine ⟨o,{ n with known := n', wanted := n.wanted.set id true },?_,?_,?_⟩
      · simp only [ordered.Listed.Insts.Bald_macho_driver_selectionNames.refer,put,get,on,ite_true,run,lift,bind_ok,bind_tc_ok,uncurry]
      · simp only [World.step,on,ite_true]; exact ⟨hold.frame fun _ => rfl,h.registered,flags⟩
      · simp only [World.step,on,ite_true]; exact found
    · refine ⟨none,{ n with wanted := n.wanted.set id true },?_,?_,?_⟩
      · simp only [ordered.Listed.Insts.Bald_macho_driver_selectionNames.refer,put,get,on,ite_false,Bool.false_eq_true,lift,bind_ok,bind_tc_ok,uncurry]
      · simp only [World.step,on,Bool.false_eq_true,ite_false]; exact ⟨h.holds.frame fun _ => rfl,h.registered,flags⟩
      · simp only [World.step,on,Bool.false_eq_true,ite_false]; rfl
  finish m h := ⟨h.holds.frame fun _ => rfl,h.registered,h.wanted⟩

theorem register_is {n : ordered.Listed} (h : Means w names files n s left) {id : Std.Usize} (lt : id.val < names) :
    ∃ o n', ordered.Listed.register n id = ok (o,n') ∧ Means w names files n' (w.step s (.register id.val)).1 (left.take (w.step s (.register id.val)).2).1 ∧
      Asked w files (w.step s (.register id.val)).2 left o := by
  obtain ⟨x,put,flags⟩ := h.registered.put lt
  have get := h.wanted.get lt
  by_cases on : s.wanted id.val = true
  · obtain ⟨o,n',run,hold,found⟩ := pulled h.holds lt
    refine ⟨o,{ n with known := n', registered := n.registered.set id true },?_,?_,?_⟩
    · simp only [ordered.Listed.register,put,get,on,ite_true,run,lift,bind_ok,bind_tc_ok,uncurry]
    · simp only [World.step,on,ite_true]; exact ⟨hold.frame fun _ => rfl,flags,h.wanted⟩
    · simp only [World.step,on,ite_true]; exact found
  · refine ⟨none,{ n with registered := n.registered.set id true },?_,?_,?_⟩
    · simp only [ordered.Listed.register,put,get,on,ite_false,Bool.false_eq_true,lift,bind_ok,bind_tc_ok,uncurry]
    · simp only [World.step,on,Bool.false_eq_true,ite_false]; exact ⟨h.holds.frame fun _ => rfl,flags,h.wanted⟩
    · simp only [World.step,on,Bool.false_eq_true,ite_false]; rfl

/-! ## The lists that `extract` gets -/

/-- What Bald gives to `ordered::extract`, for the world `w`. -/
structure Input (tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit) (w : World) (names files : Nat) (line : ordered.Line) : Prop where
  defines : line.defined.val.length = files
  refers : line.undefined.val.length = files
  eager : line.eager.val.length = files
  count : line.definers.val.length = names
  define : ∀ m v, line.defined.val[m]? = some v → v.val.map (·.val) = w.defines m ∧ ∀ id ∈ v.val, id.val < names
  refer : ∀ m v, line.undefined.val[m]? = some v → v.val.map (·.val) = w.refers m ∧ ∀ id ∈ v.val, id.val < names
  definers : ∀ i d, line.definers.val[i]? = some d → w.definer i = if d.val = Std.Usize.max then none else some d.val
  able : ∀ i m, w.definer i = some m → m < files
  tells : ∀ l a, ∃ l', tell.call_mut l a = ok ((),l')

abbrev copied := core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.marker.CopyUsize)
abbrev lookup (tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit) := ordered.extract.closure.Insts.CoreOpsFunctionFnTupleUsizeCopiedIter3Usize tell

theorem copied_reads {I T : Type} (inner : core.iter.traits.iterator.Iterator I T) (copy : core.marker.Copy T) {i : I} {xs : List T} (read : Reads inner.next i xs) :
    Reads (core.iter.traits.iterator.IteratorCopied inner copy).next ⟨i⟩ xs := by
  induction read with
  | @nil i j stop => exact .nil (j := ⟨j⟩) (by simp only [core.iter.adapters.copied.IteratorCopied.next,stop,bind_ok,bind_tc_ok,uncurry])
  | @cons i j x xs step _ ih => exact .cons (j := ⟨j⟩) (by simp only [core.iter.adapters.copied.IteratorCopied.next,step,bind_ok,bind_tc_ok,uncurry]) ih

theorem given {line : ordered.Line} (i : Input tell w names files line) : Given copied (lookup tell) tell w names files line.undefined line.defined := by
  refine ⟨i.refers,i.refer,fun m lt => ?_,i.tells⟩
  obtain ⟨v,at_⟩ : ∃ v, line.defined.val[m.val]? = some v := ⟨_,List.getElem?_eq_getElem (by rw [i.defines]; exact lt)⟩
  obtain ⟨are,small⟩ := i.define _ _ at_
  refine ⟨⟨⟨v.deref,0⟩⟩,⟨⟨v.deref,0⟩⟩,v.val,?_,rfl,?_,are,small⟩
  · have get : Slice.index_usize line.defined m = ok v := by simp [Slice.index_usize,at_]
    simp only [ordered.extract.closure.Insts.CoreOpsFunctionFnTupleUsizeCopiedIter3Usize.call,get,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.copied.default,lift,bind_ok,bind_tc_ok]
  · have same : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
    have := copied_reads _ core.marker.CopyUsize (IteratorStream.slice v.deref)
    rw [same] at this; exact this

/-! ## The loops -/

def Line.eager (line : ordered.Line) (f : Nat) : Bool := (line.eager.val[f]?).getD false

variable {line : ordered.Line} {soon : List Nat}

abbrev Now (w : World) (names files : Nat) (line : ordered.Line) (soon : List Nat) := Fits (L := L) (F := Slice (alloc.vec.Vec Std.Usize)) (Means w names files) w names files line.undefined line.defined soon

/-- The names of one archive member. -/
theorem names_are (i : Input tell w names files line) {file : Std.Usize} (lt : file.val < files) {v : Slice Std.Usize} (small : ∀ id ∈ v.val, id.val < names) (more : List Task) :
    ∀ (ids : List Std.Usize) (at_ : Nat) (s : MachoLoading.State) (left : Pool Task) (k : Walk ordered.Listed (Slice (alloc.vec.Vec Std.Usize)) L), v.val.drop at_ = ids →
    Now w names files line soon s left k → k.stack.val = [] →
    ∃ t left' k', w.walk.go s left ((((ids.map (·.val)).filter fun i => decide (w.definer i = some file.val)).map .register) ++ more) [] = w.walk.go t left' more [] ∧ k'.stack.val = [] ∧
      ordered.extract_loop1_loop0 tell line ⟨v,at_⟩ k.undefined k.defined k.loaded k.names k.stack k.read k.ordered file =
        ok (k'.undefined,k'.defined,k'.loaded,k'.names.known.definers,k'.names.known.defined,k'.names.known.pulled,k'.names.registered,k'.names.wanted,k'.stack,k'.read,k'.ordered) ∧
      Now w names files line soon t left' k' := by
  have most : files ≤ Std.Usize.max := by rw [← i.defines]; exact line.defined.property
  intro ids
  induction ids with
  | nil =>
    intro at_ s left k from_ h empty
    refine ⟨s,left,k,rfl,empty,LoopRounds.last ?_,h⟩
    simp only [ordered.extract_loop1_loop0.body,LoopRounds.noItem _ _ from_,lift,bind_ok,bind_tc_ok,uncurry]
  | cons id ids ih =>
    intro at_ s left k from_ h empty
    obtain ⟨next,from_',mem⟩ := LoopRounds.item _ _ _ _ from_
    have lt_id := small id mem
    obtain ⟨d,at_d⟩ : ∃ d, line.definers.val[id.val]? = some d := ⟨_,List.getElem?_eq_getElem (by rw [i.count]; exact lt_id)⟩
    have get : Slice.index_usize line.definers id = ok d := by simp [Slice.index_usize,at_d]
    have is := i.definers _ _ at_d
    by_cases same : d = file
    · subst same
      have mine : w.definer id.val = some d.val := by rw [is,ite_eq_right (by omega)]
      obtain ⟨o,n',run,means,found⟩ := register_is h.means lt_id
      have less : ∀ a, left.work? a = none → (left.take (w.step s (.register id.val)).2).1.work? a = none := fun a ha => by
        obtain ⟨_,_,_,_,others⟩ := Pool.take_exact (p := left) (is := (w.step s (.register id.val)).2)
        rw [others a,ha,ite_self]
      have h' : Now w names files line soon (w.step s (.register id.val)).1 (left.take (w.step s (.register id.val)).2).1 { k with names := n' } :=
        h.change means rfl rfl less fun _ h => h
      have front : (((id.val :: ids.map (·.val)).filter fun i => decide (w.definer i = some d.val)).map Task.register) ++ more =
          .register id.val :: ((((ids.map (·.val)).filter fun i => decide (w.definer i = some d.val)).map Task.register) ++ more) := by
        rw [List.filter_cons_of_pos (by simpa using mine)]; rfl
      rw [List.map_cons,front,go_step]
      match o with
      | none =>
        rw [show left.take (w.step s (.register id.val)).2 = (left,[]) from found] at h' ⊢
        obtain ⟨t,left',k',go,empty',loop_,fits⟩ := ih (at_+1) _ _ _ from_' h' empty
        refine ⟨t,left',k',go,empty',(LoopRounds.more ?_).trans loop_,fits⟩
        simp only [ordered.extract_loop1_loop0.body,next,get,run,lift,bind_ok,bind_tc_ok,uncurry,bne_self_eq_false,Bool.false_eq_true,ite_false]
      | some m =>
        obtain ⟨fine,work,there,gone⟩ := found
        have new : m.val ∉ s.loaded := fun hm => by have := (h.gone _ hm).2.1; rw [there] at this; cases this
        have new' : m.val ∉ soon := fun hm => by have := h.soon _ hm; rw [there] at this; cases this
        rw [work]
        obtain ⟨t,left',k1,go,⟨k0,load,follow⟩,empty',_,fits⟩ := one_is lawful (given i) h' empty (some id) fine gone new new'
          ((((ids.map (·.val)).filter fun i => decide (w.definer i = some d.val)).map Task.register) ++ more)
        obtain ⟨t',left'',k',go',empty'',loop_,fits'⟩ := ih (at_+1) t left' k1 from_' fits empty'
        refine ⟨t',left'',k',go.trans go',empty'',(LoopRounds.more ?_).trans loop_,fits'⟩
        simp only [ordered.extract_loop1_loop0.body,next,get,run,lift,bind_ok,bind_tc_ok,uncurry,bne_self_eq_false,Bool.false_eq_true,ite_false]
        simp only [load,follow,lift,bind_ok,bind_tc_ok]
    · have other : ¬ w.definer id.val = some file.val := by
        rw [is]; split
        · simp
        · intro e; exact same (UScalar.eq_of_val_eq (Option.some.inj e))
      have front : ((id.val :: ids.map (·.val)).filter fun i => decide (w.definer i = some file.val)) = (ids.map (·.val)).filter fun i => decide (w.definer i = some file.val) :=
        List.filter_cons_of_neg (by simpa using other)
      rw [List.map_cons,front]
      obtain ⟨t,left',k',go,empty',loop_,fits⟩ := ih (at_+1) _ _ _ from_' h empty
      refine ⟨t,left',k',go,empty',(LoopRounds.more ?_).trans loop_,fits⟩
      have : (d != file) = true := by simpa using same
      simp only [ordered.extract_loop1_loop0.body,next,get,this,lift,bind_ok,bind_tc_ok,uncurry,ite_true]

/-- All files of the command line. `soon` are those that are read when they come. -/
theorem line_is (i : Input tell w names files line) : ∀ (fs : List Std.Usize) (at_ : Nat) (s : MachoLoading.State) (left : Pool Task)
    (k : Walk ordered.Listed (Slice (alloc.vec.Vec Std.Usize)) L), line.order.val.drop at_ = fs → (∀ f ∈ fs, f.val < files) → (fs.map (·.val)).Nodup →
    Now w names files line ((fs.map (·.val)).filter (Line.eager line)) s left k → k.stack.val = [] →
    ∃ (t : MachoLoading.State) (left' : Pool Task) (k' : Walk ordered.Listed (Slice (alloc.vec.Vec Std.Usize)) L),
      w.walk.go s left ((fs.map (·.val)).flatMap (w.entry (Line.eager line))) [] = .ok (t,left') ∧ k'.stack.val = [] ∧
      ordered.extract_loop1 tell line ⟨line.order,at_⟩ k.undefined k.defined k.loaded k.names.known.definers k.names.known.defined k.names.known.pulled k.names.registered
        k.names.wanted k.stack k.read k.ordered = ok k'.ordered ∧
      Now w names files line [] t left' k' := by
  intro fs
  induction fs with
  | nil =>
    intro at_ s left k from_ _ _ h empty
    refine ⟨s,left,k,by simp [CoreLink.Walk.go],empty,LoopRounds.last ?_,h⟩
    simp only [ordered.extract_loop1.body,LoopRounds.noItem _ _ from_,lift,bind_ok,bind_tc_ok,uncurry]
  | cons f fs ih =>
    intro at_ s left k from_ small nodup h empty
    obtain ⟨next,from_',mem⟩ := LoopRounds.item _ _ _ _ from_
    rw [List.map_cons,List.nodup_cons] at nodup
    have lt := small f (by simp)
    obtain ⟨b,at_b⟩ : ∃ b, line.eager.val[f.val]? = some b := ⟨_,List.getElem?_eq_getElem (by rw [i.eager]; exact lt)⟩
    have get : Slice.index_usize line.eager f = ok b := by simp [Slice.index_usize,at_b]
    have is : Line.eager line f.val = b := by simp [Line.eager,at_b]
    rw [List.map_cons,List.flatMap_cons]
    by_cases on : b = true
    · subst on
      have first : f.val ∈ ((f :: fs).map (·.val)).filter (Line.eager line) := by simp [is]
      have h' : Now w names files line ((fs.map (·.val)).filter (Line.eager line)) s left k :=
        h.change h.means rfl rfl (fun _ h => h) fun a ha => by simp only [List.map_cons,List.mem_filter,List.mem_cons] at ha ⊢; exact ⟨.inr ha.1,ha.2⟩
      obtain ⟨t,left',k1,go,⟨k0,load,follow⟩,empty',_,fits⟩ := one_is lawful (given i) h' empty none lt (h.soon _ first)
        (fun x => (h.gone _ x).2.2 first) (fun x => nodup.1 (List.mem_filter.mp x).1) ((fs.map (·.val)).flatMap (w.entry (Line.eager line)))
      obtain ⟨t',left'',k',go',empty'',loop_,fits'⟩ := ih (at_+1) t left' k1 from_' (fun x hx => small x (by simp [hx])) nodup.2 fits empty'
      refine ⟨t',left'',k',?_,empty'',(LoopRounds.more ?_).trans loop_,fits'⟩
      · rw [World.entry,ite_eq_left is,go]; exact go'
      · simp only [ordered.extract_loop1.body,next,get,lift,bind_ok,bind_tc_ok,uncurry,ite_true]
        simp only [load,follow,lift,bind_ok,bind_tc_ok]
    · have off : b = false := by simpa using on
      subst off
      have h' : Now w names files line ((fs.map (·.val)).filter (Line.eager line)) s left k :=
        h.change h.means rfl rfl (fun _ h => h) fun a ha => by simp only [List.map_cons,List.mem_filter,List.mem_cons] at ha ⊢; exact ⟨.inr ha.1,ha.2⟩
      obtain ⟨v,at_v⟩ : ∃ v, line.defined.val[f.val]? = some v := ⟨_,List.getElem?_eq_getElem (by rw [i.defines]; exact lt)⟩
      obtain ⟨are,fine⟩ := i.define _ _ at_v
      have get_v : Slice.index_usize line.defined f = ok v := by simp [Slice.index_usize,at_v]
      have same : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
      obtain ⟨t,left',k1,go,empty',inner,fits⟩ := names_are i lt (v := v.deref) (by rw [same]; exact fine) ((fs.map (·.val)).flatMap (w.entry (Line.eager line)))
        v.val 0 s left k (by rw [same]; rfl) h' empty
      obtain ⟨t',left'',k',go',empty'',loop_,fits'⟩ := ih (at_+1) t left' k1 from_' (fun x hx => small x (by simp [hx])) nodup.2 fits empty'
      refine ⟨t',left'',k',?_,empty'',(LoopRounds.more ?_).trans loop_,fits'⟩
      · rw [World.entry,ite_eq_right (by rw [is]; decide),← are,go]; exact go'
      · simp only [ordered.extract_loop1.body,next,get,get_v,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,lift,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false]
        simp only [inner,lift,bind_ok,bind_tc_ok,uncurry]

theorem roots_is {roots : Slice Std.Usize} : ∀ (ms : List Std.Usize) (at_ : Nat) (v : alloc.vec.Vec Bool) (f : Nat → Bool), roots.val.drop at_ = ms →
    Flags v names f → (∀ m ∈ ms, m.val < names) →
    ∃ v', ordered.extract_loop0 ⟨roots,at_⟩ v = ok v' ∧ Flags v' names (fun i => decide (i ∈ ms.map (·.val)) || f i) := by
  intro ms
  induction ms with
  | nil => exact fun at_ v f from_ h _ => ⟨v,LoopRounds.last (by simp only [ordered.extract_loop0.body,LoopRounds.noItem _ _ from_,lift,bind_ok,bind_tc_ok,uncurry]),h.same fun i _ => by simp⟩
  | cons m ms ih =>
    intro at_ v f from_ h small
    obtain ⟨next,from_',_⟩ := LoopRounds.item _ _ _ _ from_
    obtain ⟨y,run,h'⟩ := h.put (small m (by simp))
    obtain ⟨v',go,fl⟩ := ih (at_+1) _ _ from_' h' fun x hx => small x (by simp [hx])
    refine ⟨v',(LoopRounds.more ?_).trans go,fl.same fun i _ => ?_⟩
    · simp only [ordered.extract_loop0.body,next,run,lift,bind_ok,bind_tc_ok,uncurry]
    · by_cases a : i = m.val <;> by_cases b : i ∈ ms.map (·.val) <;> simp_all [mark]

/-- Each file goes to its place in the order of loading. -/
theorem sorted_is {loaded : List Nat} : ∀ (xs : List Selected) (it : alloc.vec.into_iter.IntoIter Selected) (v : alloc.vec.Vec Std.Usize), it.val = xs →
    v.val.length = loaded.length → (∀ x ∈ xs, loaded[x.read.val]? = some x.member.val) →
    ∃ v', ordered.extract_loop2 it v = ok v' ∧ v'.val.length = loaded.length ∧
      ∀ k, k ∈ xs.map (·.read.val) ∨ (v.val[k]?).map (·.val) = loaded[k]? → (v'.val[k]?).map (·.val) = loaded[k]? := by
  intro xs
  induction xs with
  | nil =>
    intro it v from_ size _
    refine ⟨v,LoopRounds.last ?_,size,fun k h => h.resolve_left (by simp)⟩
    have : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split
      · rfl
      · rename_i e; rw [from_] at e; cases e
    simp only [ordered.extract_loop2.body,this,lift,bind_ok,bind_tc_ok,uncurry]
  | cons x xs ih =>
    intro it v from_ size reads
    have here := reads x (by simp)
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨it',next,rest⟩ : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x,it') ∧ it'.val = xs := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split
      · rename_i e; rw [from_] at e; cases e
      · rename_i a b e; rw [from_] at e; cases e; exact ⟨_,rfl,by simp⟩
    obtain ⟨v',go,size',all⟩ := ih it' (v.set x.read x.member) rest (by simpa using size) fun y hy => reads y (by simp [hy])
    refine ⟨v',(LoopRounds.more ?_).trans go,size',fun k hk => ?_⟩
    · have at_ : v.val[x.read.val]? = some (v.val[x.read.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [ordered.extract_loop2.body,next,alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,at_,
        lift,bind_ok,bind_tc_ok,uncurry]
    · refine all k ?_
      by_cases e : k = x.read.val
      · right; rw [e,here,alloc.vec.Vec.set_val_eq,List.getElem?_set_self (by omega)]; rfl
      · rcases hk with hk | hk
        · left; simpa [e] using hk
        · right; rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_ne (Ne.symm e)]; exact hk

/-- **Bald loads the files of a command line as the walk does**, also when objects follow archives. -/
theorem ordered_is (i : Input tell w names files line) {roots : Slice Std.Usize} {l : L} (small : ∀ r ∈ roots.val, r.val < names)
    (fine : ∀ f ∈ line.order.val, f.val < files) (once : (line.order.val.map (·.val)).Nodup) {left : Pool Task}
    (pool : ∀ m < files, left.work? m = if Line.eager line m then none else some (w.work m)) :
    ∃ v t rest, ordered.extract tell line roots l = ok v ∧
      w.walk.go { wanted := fun n => decide (n ∈ roots.val.map (·.val)) } left ((line.order.val.map (·.val)).flatMap (w.entry (Line.eager line))) [] = .ok (t,rest) ∧
      v.val.map (·.val) = t.loaded ∧ t.placed.Perm t.loaded := by
  have len : (Slice.len line.definers).val = names := by rw [← i.count]; rfl
  obtain ⟨e,run_e,ev⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneBool line.eager (fun _ _ => rfl))
  obtain ⟨a,run_a,av,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (Slice.len line.definers) rfl)
  rw [len] at av
  have ev : e.val = line.eager.val := by rw [ev]; rfl
  obtain ⟨b,run_b,wanted⟩ := roots_is roots.val 0 a _ List.drop_zero (Flags.none av) small
  let s0 : MachoLoading.State := { wanted := fun n => decide (n ∈ roots.val.map (·.val)) }
  let k0 : Walk ordered.Listed (Slice (alloc.vec.Vec Std.Usize)) L := ⟨line.undefined,line.defined,l,⟨⟨line.definers,a,e⟩,a,b⟩,.new _,0#usize,.new _⟩
  have h0 : Now w names files line ((line.order.val.map (·.val)).filter (Line.eager line)) s0 left k0 := by
    refine ⟨rfl,rfl,⟨⟨i.count,i.definers,i.able,Flags.none av,⟨by rw [ev]; exact i.eager,fun m lt => ?_⟩,fun m lt => ?_⟩,Flags.none av,wanted.same fun n _ => by simp [s0]⟩,
      rfl,rfl,?_,?_,rfl,.nil,?_,fun m hm => ?_,.nil⟩
    · change e.val[m]? = some (left.work? m).isNone
      rw [pool m lt]
      have at_ := List.getElem?_eq_getElem (show m < line.eager.val.length by rw [i.eager]; exact lt)
      rw [ev,at_]
      cases x : line.eager.val[m]'(by rw [i.eager]; exact lt) <;> simp [Line.eager,at_,x]
    · rw [pool m lt]; split <;> simp
    all_goals first
      | (obtain ⟨mem,on⟩ := List.mem_filter.mp hm; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem; rw [pool _ (fine f hf),ite_eq_left on])
      | simp [k0,s0,alloc.vec.Vec.new]
  obtain ⟨t,rest,k',go,empty,run,fits⟩ := line_is i line.order.val 0 s0 left k0 List.drop_zero fine once h0 rfl
  have many : t.loaded.length = k'.ordered.val.length := by
    rw [fits.count,empty,← fits.placed,List.length_map]; rfl
  obtain ⟨z,run_z,zv,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize (alloc.vec.Vec.len k'.ordered) rfl)
  have reads : ∀ x ∈ k'.ordered.val, t.loaded[x.read.val]? = some x.member.val := fun x hx => fits.reads x (List.mem_append.mpr (.inl hx))
  obtain ⟨v,run_v,size,all⟩ := sorted_is (loaded := t.loaded) k'.ordered.val k'.ordered z rfl (by rw [zv,many]; simp) reads
  -- As many places as files, and no place twice.
  have perm : (k'.ordered.val.map (·.read.val)).Perm (List.range t.loaded.length) := by
    have apart : (k'.ordered.val.map (·.read.val)).Nodup := by have := fits.apart; rw [empty] at this; simpa using this
    have sub : k'.ordered.val.map (·.read.val) ⊆ List.range t.loaded.length := fun k hk => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp (reads x hx)).1
    exact (List.subperm_of_subset apart sub).perm_of_length_le (by simp [many])
  have every : ∀ k < t.loaded.length, k ∈ k'.ordered.val.map (·.read.val) := fun k lt => perm.mem_iff.mpr (List.mem_range.mpr lt)
  refine ⟨v,t,rest,?_,go,List.ext_getElem? fun k => ?_,?_⟩
  · have run : ordered.extract_loop1 tell line ⟨line.order,0⟩ line.undefined line.defined l line.definers a e a b (.new _) 0#usize (.new _) = _ := run
    simp only [ordered.extract,run_e,Known.new,run_a,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run_b,run,run_z,
      lift,bind_ok,bind_tc_ok]
    exact (Straight.pass (r := alloc.vec.IntoIteratorVec.into_iter k'.ordered) rfl _).trans run_v
  · rw [List.getElem?_map]
    by_cases lt : k < t.loaded.length
    · exact all k (.inl (every k lt))
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]; rfl
  · have := perm.filterMap (fun k => t.loaded[k]?)
    rw [List.filterMap_map] at this
    have a : k'.ordered.val.filterMap ((fun k => t.loaded[k]?) ∘ fun x => x.read.val) = t.placed := by
      rw [← fits.placed,← List.filterMap_eq_map]
      exact List.filterMap_congr fun x hx => reads x hx
    have b : (List.range t.loaded.length).filterMap (fun k => t.loaded[k]?) = t.loaded := by
      have : (List.range t.loaded.length).map (fun k => t.loaded[k]?) = t.loaded.map some := by
        refine List.ext_getElem? fun k => ?_
        by_cases lt : k < t.loaded.length <;> simp [lt]
      have := congrArg (List.filterMap id) this
      simpa [List.filterMap_map,Function.comp_def] using this
    rw [a,b] at this; exact this

#print axioms lawful
#print axioms ordered_is
end MachoLoadListed
