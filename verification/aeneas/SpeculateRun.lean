import SegmentLoop

/-! `speculate`, on the Rust that ships, does what `Batch` says, for every way to run its parallel parts. Two functions that it calls
are only assumed to do what they say (`Helps`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace SpeculateRun
open AppendRows ClaimStep ClaimRows SegmentClaims SegmentWants
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What a member adds: its references and their causes. -/
abbrev Adds := alloc.vec.Vec Entry × Causes

/-- An iterator gives these items and ends. -/
inductive Lists {I A : Type} (iter : core.iter.traits.iterator.Iterator I A) : I → List A → Prop
  | nil {i i'} : iter.next i = ok (none,i') → Lists iter i []
  | cons {i i' x xs} : iter.next i = ok (some x,i') → Lists iter i' xs → Lists iter i (x :: xs)

/-- What is assumed of the functions that `speculate` calls. `drop_defined_earlier` leaves out the references that `Dropped` describes,
and `append_runs` appends slices to a vector, in order. -/
structure Helps {M : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M) : Prop where
  drops : ∀ par (t : Table) (c : Chosen (σ := σ)) flags (claimed : Slice (Std.Usize × Std.Usize)) (found found' : Slice Adds) why, claimed.val.length = found.val.length →
    bald_resolve_extract_speculate.drop_defined_earlier members par m (t,c,flags) claimed found why = ok found' →
      found'.val.map (fun x => x.1.val) = keep members m t (found.val.map fun x => x.1.val) [] (claimed.val.map Prod.snd) (found.val.map fun x => x.1.val)
  appends : ∀ {T I : Type} (copy : core.marker.Copy T) (iter : core.iter.traits.iterator.Iterator I (Slice T)) par pool (v w : alloc.vec.Vec T) it ls,
    Lists iter it ls → bald_parallel_write.append_runs copy iter par pool v it = ok w → w.val = v.val ++ (ls.map (·.val)).flatten

/-- A mapped slice iterator gives the image of each item. -/
theorem mapped {A B F : Type} (fn : core.ops.function.FnMut F A B) (f : F) (g : A → B) (run : ∀ x, fn.call_mut f x = ok (g x,f)) (s : Slice A) :
    ∀ (k n : Nat), n + k = s.val.length →
      Lists (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter A) fn) ⟨⟨s,n⟩,f⟩ ((s.val.drop n).map g) := by
  intro k
  induction k with
  | zero =>
    intro n e
    rw [List.drop_eq_nil_of_le (by omega)]
    refine .nil (i' := ⟨⟨s,n⟩,f⟩) ?_
    have : core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter A) = ok (none,⟨s,n⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_right (by simp; omega)]
    exact (Straight.pass this _).trans rfl
  | succ k ih =>
    intro n e
    have lt : n < s.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.map_cons]
    refine .cons (i' := ⟨⟨s,n+1⟩,f⟩) ?_ (ih (n+1) (by omega))
    have : core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter A) = ok (some s.val[n],⟨s,n+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (by simpa using lt)]
      rfl
    exact (Straight.pass this _).trans ((Straight.pass (run _) _).trans rfl)

section
variable {M R E : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)
  (m : M) (rename : R) (why : Bool)

/-- Work on the drain's pool is the work. -/
theorem pooled {A F : Type} {inst : core.ops.function.FnOnce F bald_par.Par A} {par pool} {work : F} {y}
    (run : bald_resolve_extract_speculate.on_drain_pool inst par pool work = ok y) : ∃ par', inst.call_once work par' = ok y := by
  unfold bald_resolve_extract_speculate.on_drain_pool at run
  cases pool with
  | none => exact ⟨_,run⟩
  | some p => exact ⟨_,run⟩

/-- The loop over the claimed members sets their flags. What it does to the claims is for messages. -/
theorem flags_exact {t : Table} {claimed : alloc.vec.Vec (Std.Usize × Std.Usize)} {iter} {c : Chosen (σ := σ)} {queue causes flags e head f}
    (start : alloc.vec.IntoIteratorSharedVec.into_iter claimed = ok iter)
    (run : bald_resolve_extract_speculate.speculate_loop members extract t c m queue causes flags e head iter = ok f) :
    ∃ (d : Chosen (σ := σ)) (flags' : Slice Bool) (e' : E), f = (d.shared_commons,d.reasons,d.causal_only,d.triggers,d.read_at,d.library_passes,d.drawing,d.followed,d.released_late,d.missed_late,d.released_needed,d.load_at,d.restart_on_conflict,d.map_walk,d.group_passes,d.weak_definers,d.weak_pairs,d.weak_order,d.providers,d.contested,d.order,d.lld_frontiers,d.lld_omit_member_causes,d.lld_picks,d.lld_conflict,d.last_lld_load,d.lld_shadowed,d.walked,d.drains,d.seeds,d.redefined,d.unproved,d.sweeps,d.group_shadows,d.visit,d.strong_definers,flags',e') ∧
      d.providers = c.providers ∧ d.contested = c.contested ∧ d.group_shadows = c.group_shadows ∧ flags'.val = claimed.val.foldl (fun l x => l.set x.2.val true) flags.val := by
  have begin_ : iter.i = 0 ∧ iter.slice.val = claimed.val := by
    unfold alloc.vec.IntoIteratorSharedVec.into_iter core.slice.Slice.iter at start
    cases ok_inj start
    exact ⟨rfl,by simp [alloc.vec.Vec.deref]⟩
  unfold bald_resolve_extract_speculate.speculate_loop at run
  refine PartialLoop.returns (inv := fun x : Chosen (σ := σ) × Slice Bool × E × core.slice.iter.Iter (Std.Usize × Std.Usize) => x.2.2.2.slice.val = claimed.val ∧ x.2.2.2.i ≤ claimed.val.length ∧
      x.1.providers = c.providers ∧ x.1.contested = c.contested ∧ x.1.group_shadows = c.group_shadows ∧ x.2.1.val = (claimed.val.take x.2.2.2.i).foldl (fun l x => l.set x.2.val true) flags.val)
    (post := fun f => ∃ (d : Chosen (σ := σ)) (flags' : Slice Bool) (e' : E), f = (d.shared_commons,d.reasons,d.causal_only,d.triggers,d.read_at,d.library_passes,d.drawing,d.followed,d.released_late,d.missed_late,d.released_needed,d.load_at,d.restart_on_conflict,d.map_walk,d.group_passes,d.weak_definers,d.weak_pairs,d.weak_order,d.providers,d.contested,d.order,d.lld_frontiers,d.lld_omit_member_causes,d.lld_picks,d.lld_conflict,d.last_lld_load,d.lld_shadowed,d.walked,d.drains,d.seeds,d.redefined,d.unproved,d.sweeps,d.group_shadows,d.visit,d.strong_definers,flags',e') ∧
      d.providers = c.providers ∧ d.contested = c.contested ∧ d.group_shadows = c.group_shadows ∧ flags'.val = claimed.val.foldl (fun l x => l.set x.2.val true) flags.val) ?step ?start run
  case start => exact ⟨begin_.2,by rw [begin_.1]; omega,rfl,rfl,rfl,by rw [begin_.1]; rfl⟩
  clear run start begin_
  rintro ⟨d,fl,e,it⟩ r ⟨slice,inside,prov,cont,shad,marks⟩ step
  dsimp only at slice inside prov cont marks step
  unfold bald_resolve_extract_speculate.speculate_loop.body at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
  obtain ⟨keeps,ends,gives⟩ := PartialLoop.next_element _ next
  dsimp only at keeps ends gives step
  cases o with
  | none =>
    cases ok_inj step
    refine ⟨d,fl,e,rfl,prov,cont,shad,?_⟩
    rw [marks,List.take_of_length_le (by have := (ends rfl).1; rw [slice] at this; exact this)]
  | some p =>
    obtain ⟨off,i⟩ := p
    obtain ⟨here,moved⟩ := gives _ rfl
    rw [slice] at here
    obtain ⟨fl',set_,step⟩ := bound step
    obtain ⟨o1,_,step⟩ := bound step
    obtain ⟨com,_,step⟩ := bound step
    obtain ⟨at_,_,step⟩ := bound step
    obtain ⟨⟨cause,d1⟩,reason,step⟩ := bound step
    obtain ⟨⟨_,e1⟩,_,step⟩ := bound step
    cases ok_inj step
    obtain ⟨p1,c1⟩ := DrainStep.caused_same reason
    have s1 : d1.group_shadows = d.group_shadows := by obtain ⟨_,e⟩ := PickNotes.caused_only reason; rw [e]
    have lt := (List.getElem?_eq_some_iff.1 here).1
    have set_ : fl'.val = fl.val.set i.val true := by
      unfold Slice.update at set_
      split at set_
      · simp at set_
      · rw [← ok_inj set_]; simp
    refine ⟨keeps ▸ slice,by dsimp only; rw [moved]; omega,p1.trans prov,c1.trans cont,s1.trans shad,?_⟩
    dsimp only
    rw [set_,marks,moved,List.take_add_one,here,List.foldl_append]
    rfl

/-- The references that the parallel part reads, and what is left of them. -/
theorem found_exact (helps : Helps (σ := σ) members m) {par : bald_par.Par} {claimed : alloc.vec.Vec (Std.Usize × Std.Usize)} {t : Table} {c : Chosen (σ := σ)} {flags : Slice Bool} {v : alloc.vec.Vec Adds}
    (run : bald_resolve_extract_speculate.speculate.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared22ParResultVecPairVecQueueEntryVecPairShared10SliceU8WhyReferrerError.call_once members names extract
      (claimed,m,t,c,rename,why,flags) par = ok (.Ok v)) :
    ∃ found, List.Forall₂ (fun (x : Std.Usize × Std.Usize) es => Finds members names m rename why t c flags x.2 es) claimed.val found ∧
      v.val.map (fun x => x.1.val) = keep members m t found [] (claimed.val.map Prod.snd) found := by
  unfold bald_resolve_extract_speculate.speculate.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared22ParResultVecPairVecQueueEntryVecPairShared10SliceU8WhyReferrerError.call_once at run
  dsimp only at run
  obtain ⟨i,h,run⟩ := bound run
  cases ok_inj (show ok (⟨par,claimed.slice⟩ : rayon.slice.Iter (Std.Usize × Std.Usize)) = ok i from h)
  obtain ⟨mp,h,run⟩ := bound run
  cases ok_inj h
  obtain ⟨r,collected,run⟩ := bound run
  obtain ⟨cf,h,run⟩ := bound run
  cases r with
  | Err x =>
    cases ok_inj h
    obtain ⟨y,_,run⟩ := bound run
    cases ok_inj run
  | Ok found =>
    cases ok_inj h
    have all := each_all (ParLaws.collect_fine (ParLaws.gives_iter par claimed.slice) _ _ collected)
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨raised,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨r1,_,run⟩ := bound run
    obtain ⟨cf1,h,run⟩ := bound run
    cases r1 with
    | Err x =>
      cases ok_inj h
      obtain ⟨y,_,run⟩ := bound run
      cases ok_inj run
    | Ok _ =>
      cases ok_inj h
      obtain ⟨⟨s2,back⟩,h,run⟩ := bound run
      cases ok_inj (show ok (found.slice,fun s => (⟨s⟩ : alloc.vec.Vec Adds)) = ok (s2,back) from h)
      obtain ⟨s3,drop,run⟩ := bound run
      cases ok_inj run
      have left_ := helps.drops _ _ _ _ _ _ _ _ (by
        have := all.length_eq
        rw [List.length_map] at this
        have e : (alloc.vec.Vec.deref claimed).val = claimed.val := by simp [alloc.vec.Vec.deref]
        rw [e]; exact this) drop
      refine ⟨found.val.map fun x => x.1.val,?_,?_⟩
      · rw [List.forall₂_map_right_iff]
        rw [List.forall₂_map_right_iff] at all
        refine all.imp fun x y one => ?_
        obtain ⟨off,i⟩ := x
        obtain ⟨o,call,one⟩ := bound one
        refine ⟨o,call,?_⟩
        cases o with
        | none => cases ok_inj one; rfl
        | some row =>
          obtain ⟨⟨r,causes,entries⟩,app,one⟩ := bound one
          obtain ⟨cf,h,one⟩ := bound one
          cases r with
          | Err x =>
            cases ok_inj h
            obtain ⟨_,h,one⟩ := bound (show (_ >>= fun e => ok (core.result.Result.Err e)) = ok _ from one)
            cases ok_inj one
          | Ok u =>
            cases ok_inj h
            cases ok_inj one
            obtain ⟨s,s1,s2⟩ := row
            unfold bald_resolve_extract_symbols.append_references at app
            obtain ⟨n,hn,rows⟩ := bound app
            exact ⟨causes,entries,n,(ok_inj hn).symm,rows,rfl⟩
      · have : (alloc.vec.Vec.deref claimed).val = claimed.val := by simp [alloc.vec.Vec.deref]
        rw [this] at left_
        exact left_

/-- **`speculate` does what `Batch` says.** The table stays the same value, because its bytes are atomics. -/
theorem speculate_exact (helps : Helps (σ := σ) members m) {par pool} {t : Table} {c c' : Chosen (σ := σ)} {queue queue' : alloc.vec.Vec Entry}
    {causes causes' : Causes} {flags flags' : Slice Bool} {range : core.ops.range.Range Std.Usize} {e e' : E} {head'}
    (run : bald_resolve_extract_speculate.speculate members names extract par pool t c m rename why queue causes flags range e = ok (.Ok head',c',causes',queue',flags',e')) :
    ∃ claimed added, Batch members names m rename why t t range.start c queue flags head' c' queue' flags' claimed added := by
  unfold bald_resolve_extract_speculate.speculate at run
  obtain ⟨seg,cut,run⟩ := bound run
  have cut_ : range.start.val ≤ range.end.val ∧ range.end.val ≤ queue.val.length ∧ seg.val = (queue.val.take range.end.val).drop range.start.val := by
    have cut : core.slice.index.SliceIndexRangeUsizeSlice.index range queue.slice = ok seg := cut
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
    split at cut
    · rename_i h
      rw [← ok_inj cut,Slice.from_val]
      refine ⟨h.1,show range.end.val ≤ queue.slice.val.length from by simpa using h.2,?_⟩
      simp only [List.slice,List.drop_take]
      rfl
    · simp at cut
  obtain ⟨wants,parallel,run⟩ := bound run
  obtain ⟨par1,parallel⟩ := pooled parallel
  obtain ⟨picked,placed,named⟩ := wants_exact members m (show bald_resolve_extract_speculate.segment_wants members par1 seg flags t m = ok wants from parallel)
  obtain ⟨⟨claimed,c1⟩,claims,run⟩ := bound run
  have claims := SegmentLoop.segment_exact members m placed named claims
  obtain ⟨iter,start,run⟩ := bound run
  obtain ⟨f,looped,run⟩ := bound run
  obtain ⟨d,flags1,e1,rfl,prov,cont,shad,marks⟩ := flags_exact members extract m start looped
  obtain ⟨r,work,run⟩ := bound run
  obtain ⟨par2,work⟩ := pooled work
  obtain ⟨cf,h,run⟩ := bound run
  cases r with
  | Err x =>
    cases ok_inj h
    obtain ⟨r1,h,run⟩ := bound run
    obtain ⟨_,_,h⟩ := bound h
    cases ok_inj h
    cases ok_inj run
  | Ok v =>
    cases ok_inj h
    obtain ⟨found,finds,left_⟩ := found_exact members names extract m rename why helps (c := d) work
    obtain ⟨i3,h,run⟩ := bound run
    cases ok_inj (show ok (⟨v.deref,0⟩ : core.slice.iter.Iter Adds) = ok i3 from h)
    obtain ⟨m1,h,run⟩ := bound run
    cases ok_inj h
    obtain ⟨queue1,app,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨causes1,_,run⟩ := bound run
    cases ok_inj run
    have grows := helps.appends _ _ _ _ _ _ _ _ (mapped _ () (fun x : Adds => x.1.deref) (fun x => Straight.pass (show alloc.vec.Vec.as_slice alloc.alloc.Global x.1 = ok x.1.deref from rfl) _) v.deref v.val.length 0 (by simp [alloc.vec.Vec.deref])) app
    have slice_ : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
    refine ⟨claimed.val,v.val.map fun x => x.1.val,cut_.1,cut_.2.1,?_,marks,⟨found,finds,left_⟩,?_⟩
    · rw [← cut_.2.2]
      exact ⟨_,c1,picked,claims,fun n => by unfold got; rw [show d.providers = c1.providers from prov],cont,shad⟩
    · rw [grows,List.drop_zero,slice_,List.map_map]
      congr 3
      funext x
      simp [alloc.vec.Vec.deref]
#print axioms speculate_exact
end
end SpeculateRun
