import DroppedSites
/-! Sites that name a local symbol of a section that the output doesn't have. The code of a folded section is still there. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths
set_option linter.unusedSimpArgs false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId FileId SectionId InputSectionId)
open bald_layout_placement (Placement)
open core.iter.traits.iterator (Iterator.all.default Iterator.find.default IteratorEnumerate IteratorSliceIter)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- If `all` says yes, each numbered element passed the test. -/
theorem all_pass {T P : Type} (pred : core.ops.function.FnMut P (Std.Usize × T) Bool) (s : Slice T) (p : P) (own : ∀ x, Every (pred.call_mut p x) fun r => r.2 = p) :
    ∀ (left i : Nat) (c : Std.Usize), i + left = s.val.length → c.val = i →
      Every (Iterator.find.default (IteratorEnumerate (IteratorSliceIter T)) pred.negate ⟨⟨s,i⟩,c⟩ p) fun r => r.1 = none →
        ∀ (n : Std.Usize) (h : n.val < s.val.length), i ≤ n.val → pred.call_mut p (n,s.val[n.val]) = ok (true,p) := by
  intro left
  induction left with
  | zero =>
    intro i c len is
    unfold Iterator.find.default
    refine looped_ ?_
    refine Every.known (x := (none,⟨⟨s,i⟩,c⟩)) ?_ (Every.value fun _ n h more => by omega)
    show core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    simp only [LoopRounds.noItem s i (by simp; omega),bind_ok,bind_tc_ok,uncurry]
  | succ left ih =>
    intro i c len is
    unfold Iterator.find.default
    refine looped_ ?_
    have at_ : i < s.val.length := by omega
    have next_ := (LoopRounds.item s i s.val[i] (s.val.drop (i+1)) (List.drop_eq_getElem_cons at_)).1
    refine Every.step fun (o,it) e => ?_
    have e : core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter T) ⟨⟨s,i⟩,c⟩ = ok (o,it) := e
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at e
    obtain ⟨c',cv,add⟩ : ∃ c' : Std.Usize, c'.val = i + 1 ∧ c + 1#usize = ok c' := by
      obtain ⟨z,run,zv⟩ := Straight.result (Std.Usize.add_spec (x := c) (y := 1#usize) (by have := s.property; scalar_tac))
      exact ⟨z,by simpa [is] using zv,run⟩
    have e' : (ok (some (c,s.val[i]),⟨⟨s,i+1⟩,c'⟩) : Result (Option (Std.Usize × T) × core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T))) = ok (o,it) := by
      rw [← e]
      simp only [next_,add,bind_ok,bind_tc_ok,uncurry]
    rw [ok.injEq,Prod.mk.injEq] at e'
    obtain ⟨rfl,rfl⟩ := e'
    refine Every.step fun (yes,q) e2 => ?_
    simp only [core.ops.function.FnMut.negate] at e2
    obtain ⟨b,e3,rfl,rfl⟩ : ∃ b, pred.call_mut p (c,s.val[i]) = ok (b,p) ∧ yes = !b ∧ q = p := by
      cases k : pred.call_mut p (c,s.val[i]) <;> rw [k] at e2 <;> simp at e2
      rename_i r
      have := own _ _ k
      obtain ⟨x,y⟩ := r
      simp only [ok.injEq,Prod.mk.injEq,uncurry] at this e2
      exact ⟨x,by rw [this],e2.1.symm,by rw [← this]; exact e2.2.symm⟩
    cases b with
    | false => exact Every.value fun no => by cases no
    | true =>
      refine Every.value ?_
      refine (ih (i+1) c' (by omega) cv).imp fun r h no n inside more => ?_
      by_cases here : n.val = i
      · have : n = c := UScalar.eq_of_val_eq (by omega)
        subst this
        simpa [is] using e3
      · exact h no n inside (by omega)
#print axioms all_pass

/-- Symbol `n` is local, and its section isn't in the output, nor is another one in its place. -/
def Lost (placements : Slice Placement) (folded : bald_folded_sections.FoldedSections) (f : FileId) (o : ObjectFile (σ := σ)) (n : Std.Usize) : Prop :=
  n < o.first_global ∧ ∃ sec j place id, ObjectFile.sym_real_section o n = ok (some sec) ∧ SectionId.index sec = ok j ∧ Slice.index_usize placements j = ok place ∧
    place.out_sec = bald_layout_placement.DROPPED ∧ InputSectionId.new f sec = ok id ∧ bald_folded_sections.FoldedSections.contains folded id = ok false

omit [ForeignCalls σ] in
theorem lost_ (placements : Slice Placement) (folded : bald_folded_sections.FoldedSections) (f : FileId) (o : ObjectFile (σ := σ)) (n : Std.Usize) :
    Every (eligibility.retain_local_targets.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut (o,placements,folded,f) n) fun r =>
      r.2 = (o,placements,folded,f) ∧ (r.1 = false ↔ Lost placements folded f o n) := by
  unfold eligibility.retain_local_targets.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  refine Every.either (fun x => Every.value ⟨rfl,⟨fun no => (by cases no),fun h => absurd h.1 (by scalar_tac)⟩⟩) (fun x => ?_)
  refine Every.step fun s e1 => ?_
  cases s with
  | none =>
    refine Every.known rfl (Every.value ⟨rfl,⟨fun no => (by cases no),?_⟩⟩)
    rintro ⟨_,_,_,_,_,a,_⟩
    rw [e1] at a; simp at a
  | some sec =>
    refine Every.step fun b run => Every.value ⟨rfl,?_⟩
    show b = false ↔ _
    have : Every (eligibility.retain_local_targets.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once (placements,folded,f) sec) fun b => b = false ↔ Lost placements folded f o n := by
      unfold eligibility.retain_local_targets.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once
      refine Every.step fun j e2 => Every.step fun place e3 => ?_
      have ne_ : core.cmp.PartialEq.ne.trait_default bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget place.out_sec bald_layout_placement.DROPPED =
          ok (!decide (place.out_sec = bald_layout_placement.DROPPED)) := by
        simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget,
          bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq]
      refine Every.known ne_ ?_
      refine Every.either (fun x => Every.value ⟨fun no => (by cases no),?_⟩) (fun x => Every.step fun id e4 => fun b e5 => ?_)
      · rintro ⟨_,_,_,_,_,a,b,c,d,_⟩
        rw [e1,ok.injEq,Option.some.injEq] at a; subst a
        rw [e2,ok.injEq] at b; subst b
        rw [e3,ok.injEq] at c; subst c
        simp [d] at x
      · refine ⟨fun is => ⟨by scalar_tac,sec,j,place,id,e1,e2,e3,UScalar.eq_of_val_eq (by simpa using x),e4,by rw [e5,is]⟩,?_⟩
        rintro ⟨_,_,_,_,_,a,b,c,d,e,g⟩
        rw [e1,ok.injEq,Option.some.injEq] at a; subst a
        rw [e4,ok.injEq] at e; subst e
        rw [e5,ok.injEq] at g; exact g
    exact this b run
#print axioms lost_

omit [ForeignCalls σ] in
/-- What the short cut asks of a symbol. -/
theorem fine_ (placements : Slice Placement) (folded : bald_folded_sections.FoldedSections) (f : FileId) (o : ObjectFile (σ := σ)) (n : Std.Usize) (y : bald_elf_abi.Sym) :
    Every (eligibility.retain_local_targets.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared11SymBool.call_mut (o,placements,folded,f) (n,y)) fun r =>
      r.2 = (o,placements,folded,f) ∧ (r.1 = true → ¬ Lost placements folded f o n) := by
  have body : Every (do
      let s ← ObjectFile.sym_real_section o n
      let b ← core.option.Option.is_none_or eligibility.retain_local_targets.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool s (placements,folded,f)
      ok (b,((o,placements,folded,f) : eligibility.retain_local_targets.closure.closure))) fun r => r.2 = (o,placements,folded,f) ∧ (r.1 = true → ¬ Lost placements folded f o n) := by
    refine Every.step fun s e1 => Every.step fun b run => Every.value ⟨rfl,fun yes => ?_⟩
    rintro ⟨_,sec,j,place,id,a,b',c,d,e,g⟩
    rw [e1,ok.injEq] at a; subst a
    have run : eligibility.retain_local_targets.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once (placements,folded,f) sec = ok b := run
    have inside : placements.val[j.val]? = some place := by
      have : j.val < placements.val.length := by
        by_contra no
        simp [Slice.index_usize,List.getElem?_eq_none (by omega : placements.val.length ≤ j.val)] at c
      simp [Slice.index_usize,List.getElem?_eq_getElem this] at c
      rw [List.getElem?_eq_getElem this,c]
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Placement) placements j = ok (some place) := by
      simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,inside]
    simp [eligibility.retain_local_targets.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,b',get,core.option.Option.is_some_and,
      eligibility.retain_local_targets.closure.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared20PlacementBool.call_once,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,d,e,g] at run
    simp only at yes
    rw [run] at yes; cases yes
  unfold eligibility.retain_local_targets.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared11SymBool.call_mut
  refine Every.either (fun _ => ?_) (fun _ => body)
  exact Every.either (fun _ => Every.value ⟨rfl,fun no => by cases no⟩) (fun _ => body)

/-- **`retain_local_targets` leaves out exactly the sites that name a local symbol of a lost section**, also where it skips the look at each site. -/
theorem local_targets (o : ObjectFile (σ := σ)) (placements : Slice Placement) (f : FileId) (folded : bald_folded_sections.FoldedSections) (sites : alloc.vec.Vec SectionRelocationId) :
    Every (eligibility.retain_local_targets o placements f folded sites) fun r => r.1 = .Ok () → Leaves o (Lost placements folded f o) sites.val r.2.val := by
  have slow : Every (do
      let (r,sites1,_) ← bald_reloc_recovery.excluded.retain_by_symbol eligibility.retain_local_targets.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool o sites (o,placements,folded,f)
      ok (r,sites1)) fun r => r.1 = .Ok () → Leaves o (Lost placements folded f o) sites.val r.2.val :=
    Every.step fun (r,left,_) run => Every.value fun fine => leaves (fun n => lost_ placements folded f o n) _ run fine
  have none_ (h : ∀ n, ¬ Lost placements folded f o n) : Leaves o (Lost placements folded f o) sites.val sites.val :=
    ⟨List.Sublist.refl _,fun s m no => absurd m no,fun _ _ n _ => h n⟩
  unfold eligibility.retain_local_targets
  refine Every.step fun b e => Every.either (fun x => Every.value fun _ => ?_) (fun _ => Every.step fun b1 _ => ?_)
  · have : sites.val = [] := by
      subst x; simpa [alloc.vec.Vec.is_empty] using e
    rw [this]
    exact ⟨.slnil,by simp,by simp⟩
  refine Every.either (fun _ => Every.step fun i1 _ => ?_) (fun _ => slow)
  refine Every.either (fun _ => Every.step fun part e2 => Every.step fun b2 e3 => ?_) (fun _ => slow)
  refine Every.either (fun yes => Every.value fun _ => none_ ?_) (fun _ => slow)
  subst yes
  cases part with
  | none => simp [core.option.Option.is_some_and] at e3
  | some part =>
    intro n lost
    have local_ : n.val < part.val.length := by
      have := lost.1
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get] at e2
      split at e2 <;> simp at e2
      subst e2
      simp [List.slice]
      scalar_tac
    have run : eligibility.retain_local_targets.closure.Insts.CoreOpsFunctionFnOnceTupleShared5SliceSymBool.call_once (o,placements,folded,f) part = ok true := e3
    have : Every (eligibility.retain_local_targets.closure.Insts.CoreOpsFunctionFnOnceTupleShared5SliceSymBool.call_once (o,placements,folded,f) part) fun b => b = true →
        ∀ (n : Std.Usize) (h : n.val < part.val.length),
          eligibility.retain_local_targets.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared11SymBool.call_mut (o,placements,folded,f) (n,part.val[n.val]) = ok (true,(o,placements,folded,f)) := by
      unfold eligibility.retain_local_targets.closure.Insts.CoreOpsFunctionFnOnceTupleShared5SliceSymBool.call_once
      refine Every.known (x := ⟨part,0⟩) rfl (Every.known (x := ⟨⟨part,0⟩,0#usize⟩) rfl ?_)
      refine Every.step fun (b,_) e4 => Every.value fun yes => ?_
      have yes : b = true := yes
      subst yes
      unfold Iterator.all.default at e4
      have : Every (Iterator.find.default (IteratorEnumerate (IteratorSliceIter bald_elf_abi.Sym))
          eligibility.retain_local_targets.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared11SymBool.negate ⟨⟨part,0⟩,0#usize⟩ (o,placements,folded,f)) fun r => r.1 = none := by
        intro r e5
        rw [e5] at e4
        obtain ⟨u,w⟩ := r
        simp at e4
        exact e4.1
      cases e5 : Iterator.find.default (IteratorEnumerate (IteratorSliceIter bald_elf_abi.Sym))
          eligibility.retain_local_targets.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared11SymBool.negate ⟨⟨part,0⟩,0#usize⟩ (o,placements,folded,f) <;> rw [e5] at e4 <;> try (simp at e4; done)
      intro n h
      exact all_pass _ part _ (fun x => (fine_ placements folded f o x.1 x.2).imp fun _ h => h.1) part.val.length 0 0#usize (by omega) rfl _ e5 (this _ e5) n h (Nat.zero_le _)
    exact (fine_ placements folded f o n _ _ (this true run rfl n local_)).2 rfl lost
#print axioms local_targets
end DroppedSites
