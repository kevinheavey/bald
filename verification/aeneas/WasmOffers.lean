import WasmNamed
import PartialLoop

/-! The numbers of the names that each archive member offers (`bald_wasm_archive_index::intern`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_resolve bald_wasm_archive_resolve.bald_wasm_archive_index ParseRun
namespace WasmOffers
open WasmNamed (Made Spells push_exact input_exact)
abbrev Names := bald_wasm_names.names.Names
abbrev Lazy := bald_wasm_archive.archive.Lazy
set_option linter.unusedSectionVars false
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Numbers stand for these names, one by one. -/
def Row (n : Names) (zs : List Str) (ids : List Std.Usize) : Prop := List.Forall₂ (fun z i => Spells n i.val z) zs ids

/-- Every number that `n` has given out still counts. -/
def Later (n n' : Names) : Prop := ∀ j z, Spells n j z → Spells n' j z

theorem Row.later {n n' zs ids} (h : Row n zs ids) (l : Later n n') : Row n' zs ids := h.imp fun _ _ s => l _ _ s

theorem number_right {n n' : Names} {zs : Slice Str} {ids ids'} (made : Made n) (run : number n zs ids = ok (n',ids')) :
    Made n' ∧ Later n n' ∧ ∃ new, ids'.val = ids.val ++ new ∧ Row n' zs.val new := by
  unfold number at run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨zs,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  obtain ⟨⟨t,v,ids1⟩,walk,last⟩ := bind_ok.mp run
  unfold number_loop at walk
  have := same last
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  refine PartialLoop.returns (inv := fun x => x.1.slice = zs ∧ Made x.2.1 ∧ Later n x.2.1 ∧
      ∃ new, x.2.2.val = ids.val ++ new ∧ Row x.2.1 (zs.val.take x.1.i) new)
    (post := fun r => Made ⟨r.1,r.2.1⟩ ∧ Later n ⟨r.1,r.2.1⟩ ∧ ∃ new, r.2.2.val = ids.val ++ new ∧ Row ⟨r.1,r.2.1⟩ zs.val new)
    ?_ ⟨rfl,made,fun _ _ h => h,[],by simp,by simp [Row]⟩ walk
  rintro ⟨it,m0,l⟩ r ⟨rfl,made,later,new,l_,row⟩ one
  simp only at made later l_ row one
  unfold number_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at row
    exact ⟨made,later,new,l_,row⟩
  | some z =>
    obtain ⟨at_,step_⟩ := some_ z rfl
    obtain ⟨⟨i,m⟩,gave,one⟩ := bind_ok.mp one
    obtain ⟨l',push,one⟩ := bind_ok.mp one
    cases same one
    have given := input_exact made gave
    refine ⟨slice_,given.made,fun j z h => given.kept j z (later j z h),new ++ [i],?_,?_⟩
    · simp only [push_exact push,l_,List.append_assoc]
    · simp only [step_,List.take_add_one,at_,Option.toList_some]
      exact List.rel_append (row.later given.kept) (.cons given.number .nil)

/-- The names that a member offers. Only native members are looked at here. -/
def namesOf (l : Lazy) : List Str := match l.providers with | .Native v => v.val | _ => []

def Native (l : Lazy) : Prop := ∃ v, l.providers = .Native v

/-- The numbers of each member's names are next to each other, and `lengths` cuts them apart. -/
theorem number_exact {n n' : Names} {lazy : Slice Lazy} {ids ids' lengths} (made : Made n) (native : ∀ l ∈ lazy.val, Native l)
    (run : number_all n lazy ids = ok (lengths,n',ids')) :
    Made n' ∧ Later n n' ∧ ∃ rows : List (List Std.Usize), ids'.val = ids.val ++ rows.flatten ∧ lengths.val.map (·.val) = rows.map List.length ∧
      List.Forall₂ (fun l row => Row n' (namesOf l) row) lazy.val rows := by
  unfold number_all at run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨lazy,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  obtain ⟨⟨t,v,ids1,lengths1⟩,walk,last⟩ := bind_ok.mp run
  have := same last
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl,rfl⟩ := this
  let Good (t : bald_wasm_names.names.Tables) (v : alloc.vec.Vec (alloc.borrow.Cow Str String)) (l len : alloc.vec.Vec Std.Usize) (done_ : List Lazy) : Prop :=
    Made ⟨t,v⟩ ∧ Later n ⟨t,v⟩ ∧ ∃ rows : List (List Std.Usize), l.val = ids.val ++ rows.flatten ∧ len.val.map (·.val) = rows.map List.length ∧
      List.Forall₂ (fun l row => Row ⟨t,v⟩ (namesOf l) row) done_ rows
  show Good t v ids1 lengths1 lazy.val
  unfold number_all_loop at walk
  refine PartialLoop.returns (inv := fun x => x.1.slice = lazy ∧ Good x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (lazy.val.take x.1.i))
    (post := fun r => Good r.1 r.2.1 r.2.2.1 r.2.2.2 lazy.val) ?_ ⟨rfl,made,fun _ _ h => h,[],by simp,by simp [alloc.vec.Vec.with_capacity],by simp⟩ walk
  rintro ⟨it,t,v,l,len⟩ r ⟨rfl,made,later,rows,l_,len_,each⟩ one
  simp only at made later l_ len_ each one
  unfold number_all_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at each
    exact ⟨made,later,rows,l_,len_,each⟩
  | some m =>
    obtain ⟨at_,step_⟩ := some_ m rfl
    obtain ⟨vs,kind⟩ := native m (List.mem_of_getElem? at_)
    obtain ⟨b,is_,one⟩ := bind_ok.mp one
    have : b = true := by
      unfold bald_wasm_archive.archive.Lazy.is_native at is_
      rw [kind] at is_; exact (same is_).symm
    subst this
    obtain ⟨⟨t1,v1,l1⟩,given,one⟩ := bind_ok.mp one
    rw [ite_eq_left rfl] at given
    obtain ⟨s,list,given⟩ := bind_ok.mp given
    have s_ : s.val = namesOf m := by
      unfold bald_wasm_archive.archive.Lazy.native_definitions at list
      unfold namesOf
      rw [kind] at list ⊢
      rw [← same list]; simp [alloc.vec.Vec.deref]
    obtain ⟨⟨n1,l2⟩,numbered,e⟩ := bind_ok.mp given
    have := same e
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    obtain ⟨made1,later1,new,new_,row⟩ := number_right made numbered
    obtain ⟨c,minus_,one⟩ := bind_ok.mp one
    obtain ⟨len1,push,one⟩ := bind_ok.mp one
    cases same one
    have c_ : c.val = new.length := by
      have le : (alloc.vec.Vec.len l).val ≤ (alloc.vec.Vec.len l2).val := by simp [new_]
      obtain ⟨w,a,b,e⟩ := Straight.minusSize _ _ le
      have : c = w := by first | exact same (minus_.symm.trans a) | exact (same minus_).symm.trans b
      rw [this,e]; simp [new_]
    refine ⟨slice_,made1,fun j z h => later1 j z (later j z h),rows ++ [new],?_,?_,?_⟩
    · simp only [new_,l_,List.flatten_append,List.flatten_singleton,List.append_assoc]
    · simp only [push_exact push,List.map_append,len_,List.map_cons,List.map_nil,c_]
    · simp only [step_,List.take_add_one,at_,Option.toList_some]
      exact List.rel_append (each.imp fun _ _ h => h.later later1) (.cons (s_ ▸ row) .nil)

/-- **The cuts give back the parts** that were put together. -/
theorem cut_exact {ids lengths : Slice Std.Usize} {out} (run : rows ids lengths = ok out) {parts : List (List Std.Usize)}
    (whole : ids.val = parts.flatten) (cuts : lengths.val.map (·.val) = parts.map List.length) : out.val.map (·.val) = parts := by
  unfold rows at run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨lengths,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  obtain ⟨⟨out1,start⟩,walk,last⟩ := bind_ok.mp run
  obtain ⟨_,_,last⟩ := bind_ok.mp last
  cases same last
  unfold rows_loop at walk
  have size : lengths.val.length = parts.length := by simpa using congrArg List.length cuts
  refine PartialLoop.returns (inv := fun x => x.1.slice = lengths ∧ x.2.1.val.map (·.val) = parts.take x.1.i ∧ x.2.2.val = (parts.take x.1.i).flatten.length)
    (post := fun r => r.1.val.map (·.val) = parts) ?_ ⟨rfl,by simp [alloc.vec.Vec.with_capacity],by simp⟩ walk
  rintro ⟨it,o,start⟩ r ⟨rfl,o_,start_⟩ one
  simp only at o_ start_ one
  unfold rows_loop.body at one
  obtain ⟨⟨q,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases q with
  | none =>
    cases same one
    rw [List.take_of_length_le (size ▸ (none_ rfl).1)] at o_
    exact o_
  | some c =>
    obtain ⟨at_,step_⟩ := some_ c rfl
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨p,hp⟩ : ∃ p, parts[it.i]? = some p := ⟨_,List.getElem?_eq_getElem (size ▸ lt)⟩
    have c_ : c.val = p.length := by
      have := congrArg (·[it.i]?) cuts
      simp only [List.getElem?_map,at_,hp,Option.map_some] at this
      exact Option.some.inj this
    obtain ⟨e,plus_,one⟩ := bind_ok.mp one
    obtain ⟨s,cut,one⟩ := bind_ok.mp one
    obtain ⟨o1,push,one⟩ := bind_ok.mp one
    cases same one
    have take_ : parts.take (it.i+1) = parts.take it.i ++ [p] := by rw [List.take_add_one,hp]; rfl
    have split_ : parts = parts.take it.i ++ p :: parts.drop (it.i+1) := by
      obtain ⟨lt',rfl⟩ := List.getElem?_eq_some_iff.mp hp
      rw [← List.drop_eq_getElem_cons,List.take_append_drop]
    have all_ : ids.val = (parts.take it.i).flatten ++ (p ++ (parts.drop (it.i+1)).flatten) := by
      rw [whole]; conv => lhs; rw [split_]
      simp
    have fits : start.val + c.val ≤ (Slice.len ids).val := by
      have := congrArg List.length all_
      simp only [List.length_append] at this
      rw [Slice.len_val]; show _ ≤ ids.val.length; omega
    have e_ : e.val = start.val + c.val := by first | exact plus plus_ | exact wrapped plus_ fits
    have s_ : s.val = p := by
      have cut : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start,e⟩ ids = ok s := cut
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
      split at cut
      · rw [← same cut]
        simp only [Slice.from_val,List.slice,all_,e_,c_,start_]
        rw [List.drop_left' rfl,Nat.add_sub_cancel_left,List.take_left' rfl]
      · exact absurd cut (by simp)
    refine ⟨slice_,?_,?_⟩
    · simp only [push_exact push,List.map_append,o_,step_,take_,List.map_cons,List.map_nil,s_]
    · simp only [step_,take_,e_,start_,c_]; simp

/-- **Which names each member offers:** the numbers in its row stand for its names, in their order (`Setting.Good.definitions`). -/
theorem offers_exact {n n' : Names} {lazy : Slice Lazy} {ids' lengths out} (made : Made n) (native : ∀ l ∈ lazy.val, Native l)
    (all : number_all n lazy (.new _) = ok (lengths,n',ids')) (cut : rows (alloc.vec.Vec.deref ids') (alloc.vec.Vec.deref lengths) = ok out) :
    Made n' ∧ Later n n' ∧ List.Forall₂ (fun l (row : Slice Std.Usize) => Row n' (namesOf l) row.val) lazy.val out.val := by
  obtain ⟨made',later,parts,whole,cuts,each⟩ := number_exact made native all
  have := cut_exact cut (parts := parts) (by simpa [alloc.vec.Vec.deref] using whole) (by simpa [alloc.vec.Vec.deref] using cuts)
  rw [← this,List.forall₂_map_right_iff] at each
  exact ⟨made',later,each⟩

#print axioms number_exact
#print axioms cut_exact
#print axioms offers_exact
end WasmOffers
