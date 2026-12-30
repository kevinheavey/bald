import MachoStack
import ParLaws

/-! `groups` in `bald-macho-layout` puts each output section into exactly one segment, the one with its name. -/
open Aeneas Aeneas.Std Result bald_macho_layout
open LoopInverse (step got rounds indexed)
open core.iter.traits.iterator
namespace MachoGroups
set_option linter.unusedSimpArgs false

/-- The name of a section's segment. -/
def named (secs : List bald_macho_core.OutSec) (i : bald_macho_ids.OutputSectionId) : List Std.U8 :=
  ((secs[i.val]?).map fun s => alloc.string.String.bytes s.segname).getD []

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

/-- The sections of one segment. -/
theorem of_segment_is {secs : Slice bald_macho_core.OutSec} {order : Slice bald_macho_ids.OutputSectionId} {title : Str} (inside : ∀ i ∈ order.val, i.val < secs.val.length)
    {v} (run : of_segment secs order title = ok v) : v.val = order.val.filter fun i => decide (named secs.val i = title.val) := by
  unfold of_segment at run
  have all := ((Iterator.Yields.ofSlice order 0).copied bald_macho_ids.OutputSectionId.Insts.CoreMarkerCopy).filter
    of_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdBool (secs,title) (fun i => decide (named secs.val i = title.val)) (by
      intro i m
      have less := inside i (by simpa using m)
      obtain ⟨s,s1,s2⟩ := Straight.result (Slice.index_usize_spec secs (UScalar.cast .Usize i) (by rw [wide]; exact less))
      simp only [of_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdBool]
      unfold of_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared6OutputSectionIdBool.call_mut alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq
        alloc.string.String.Insts.CoreCmpPartialEqStr.eq
      simp only [uncurry,bald_macho_ids.OutputSectionId.index,lift,bind_ok,s1]
      have : named secs.val i = alloc.string.String.bytes s.segname := by
        unfold named
        rw [List.getElem?_eq_getElem less,s2]; simp [wide]
      rw [this])
  rw [List.drop_zero] at all
  obtain ⟨w,made,w_⟩ := all.collect (Nat.le_trans (List.length_filter_le ..) order.property)
  have made : of_segment secs order title = ok w := by
    unfold of_segment
    simp only [core.slice.Slice.iter,Iterator.copied.default,Iterator.filter.default,bind_ok]
    exact made
  unfold of_segment at made
  rw [← w_]
  exact congrArg _ (got (run.symm.trans made))

/-- **What a map over a slice collects**, if it succeeds and its function has no state. -/
theorem mapped {T U F : Type} {fn : core.ops.function.FnMut F T U} {f : F} {s : Slice T} (still : ∀ x y g, fn.call_mut f x = ok (y,g) → g = f) :
    ∀ (n : Nat) (acc out : List U), alloc.vec.FromIteratorVec.iterToList (IteratorMap (IteratorSliceIter T) fn) ⟨⟨s,n⟩,f⟩ acc = ok out →
      ∃ ys, out = acc.reverse ++ ys ∧ List.Forall₂ (fun x y => fn.call_mut f x = ok (y,f)) (s.val.drop n) ys := by
  intro n
  generalize left : s.val.length-n = k
  induction k generalizing n with
  | zero =>
    intro acc out run
    have none_ : s.val.drop n = [] := List.drop_eq_nil_of_le (by omega)
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    have next : (IteratorMap (IteratorSliceIter T) fn).next ⟨⟨s,n⟩,f⟩ = ok (none,⟨⟨s,n⟩,f⟩) := by
      change core.iter.adapters.map.Map.next _ _ _ = _
      unfold core.iter.adapters.map.Map.next
      rw [show (IteratorSliceIter T).next ⟨s,n⟩ = _ from LoopRounds.noItem s n none_]
      simp only [bind_ok,uncurry]
    obtain ⟨⟨o,it⟩,call,run⟩ := step run
    obtain ⟨rfl,rfl⟩ : none = o ∧ _ = it := by simpa using got (next.symm.trans call)
    exact ⟨[],by rw [← got run]; simp,by rw [none_]; exact .nil⟩
  | succ k ih =>
    intro acc out run
    obtain ⟨x,xs,here_⟩ : ∃ x xs, s.val.drop n = x :: xs := by
      cases e : s.val.drop n with
      | nil => have := List.drop_eq_nil_iff.mp e; omega
      | cons x xs => exact ⟨x,xs,rfl⟩
    obtain ⟨item,rest,_⟩ := LoopRounds.item s n x xs here_
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    have next : (IteratorMap (IteratorSliceIter T) fn).next ⟨⟨s,n⟩,f⟩ = (do let (y,g) ← fn.call_mut f x; ok (some y,⟨⟨s,n+1⟩,g⟩)) := by
      change core.iter.adapters.map.Map.next _ _ _ = _
      unfold core.iter.adapters.map.Map.next
      rw [show (IteratorSliceIter T).next ⟨s,n⟩ = _ from item]
      simp only [bind_ok,uncurry]
    obtain ⟨⟨o,it⟩,call,rest_⟩ := step run
    obtain ⟨⟨y,g⟩,y_,call⟩ := step (next.symm.trans call)
    obtain ⟨rfl,rfl⟩ : some y = o ∧ _ = it := by simpa using got call
    obtain rfl := still _ _ _ y_
    obtain ⟨ys,e,all⟩ := ih (n+1) (by omega) (y :: acc) out rest_
    exact ⟨y :: ys,by rw [e]; simp,by rw [here_]; exact .cons y_ (rest ▸ all)⟩

/-! ## The names of the segments -/

abbrev bytes := alloc.string.String.bytes

theorem bytes_inj {s t : String} (h : bytes s = bytes t) : s = t := by
  have h := congrArg (List.map fun b : Std.U8 => UInt8.ofBitVec b.bv) h
  simp only [bytes,alloc.string.String.bytes,List.map_map] at h
  have same : ((fun b : Std.U8 => UInt8.ofBitVec b.bv) ∘ fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) = id := rfl
  rw [same,List.map_id,List.map_id] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

/-- `contains` on names. -/
theorem has_is {v : Slice String} {x : String} {b} (run : core.slice.Slice.contains alloc.string.String.Insts.CoreCmpPartialEqString v x = ok b) : b = true ↔ x ∈ v.val := by
  unfold core.slice.Slice.contains at run
  have all : ∀ l : List String, List.anyM (fun y => alloc.string.String.Insts.CoreCmpPartialEqString.eq x y) l = ok (decide (x ∈ l)) := by
    intro l
    induction l with
    | nil => simp; rfl
    | cons y l ih =>
      rw [List.anyM_cons]
      simp only [alloc.string.String.Insts.CoreCmpPartialEqString.eq,bind_tc_ok]
      by_cases e : x = y
      · simp [e]; rfl
      · simp only [e,decide_false,Bool.false_eq_true,ite_false]
        simp only [alloc.string.String.Insts.CoreCmpPartialEqString.eq] at ih
        rw [ih]; simp [e]
  rw [← got ((all v.val).symm.trans run)]
  exact decide_eq_true_iff

theorem text_name : ∀ {s : String}, bytes s = (toStr "__TEXT").val ↔ s = "__TEXT" := by
  intro s
  have lit : bytes "__TEXT" = (toStr "__TEXT").val := by decide +kernel
  rw [← lit]
  exact ⟨bytes_inj,fun h => by rw [h]⟩

/-- Names of other segments than `__TEXT`, each once. -/
structure Titles (l : List String) : Prop where
  once : l.Nodup
  other : "__TEXT" ∉ l
  short : ∀ s ∈ l, (bytes s).length ≤ Std.Usize.max

theorem Titles.add {l : List String} (h : Titles l) {s : String} (fresh : s ∉ l) (ne : s ≠ "__TEXT") (short : (bytes s).length ≤ Std.Usize.max) : Titles (l ++ [s]) :=
  ⟨List.nodup_append.mpr ⟨h.once,by simp,fun a ha b hb => by rw [List.mem_singleton.mp hb]; rintro rfl; exact fresh ha⟩,by simp [h.other,Ne.symm ne],fun a m => by
    rcases List.mem_append.mp m with m | m
    · exact h.short a m
    · rw [List.mem_singleton.mp m]; exact short⟩

/-- What a slice iterator gives. -/
theorem next_is {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α} (run : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    (o = none ∧ it.slice.val.length ≤ it.i) ∨ ∃ x, o = some x ∧ it.slice.val[it.i]? = some x ∧ it'.slice = it.slice ∧ it'.i = it.i+1 := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run
  · rename_i less
    obtain ⟨rfl,rfl⟩ : _ = o ∧ _ = it' := by simpa using got run
    exact .inr ⟨_,rfl,List.getElem?_eq_getElem _,rfl,rfl⟩
  · rename_i past
    obtain ⟨rfl,_⟩ : _ = o ∧ _ = it' := by simpa using got run
    exact .inl ⟨rfl,Nat.le_of_not_lt past⟩

theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← got run]; simp
  · simp at run

theorem str_eq {s l : Str} {b} (run : core.str.traits.PartialEqStr.eq s l = ok b) : b = true ↔ s = l := by
  unfold core.str.traits.PartialEqStr.eq at run
  rw [← got run]; exact decide_eq_true_iff

theorem as_is {s : String} {t : Str} (run : alloc.string.String.as_str s = ok t) : bytes s = t.val := alloc.string.String.bytes_of_borrow run

theorem clone_is {s t : String} (run : alloc.string.String.Insts.CoreCloneClone.clone s = ok t) : t = s := (got run).symm

/-- Whether a name is one of two. -/
theorem either_is {t a b : Str} {γ : Type} {i : γ} {c r} (first : core.str.traits.PartialEqStr.eq t a = ok c)
    (run : (if c then ok (i,true) else do
        let d ← core.str.traits.PartialEqStr.eq t b
        ok (i,d)) = ok r) : r.1 = i ∧ (r.2 = true ↔ t = a ∨ t = b) := by
  have c_ := str_eq first
  cases c with
  | true => rw [← got (show ok (i,true) = ok r from run)]; exact ⟨rfl,by simp [c_.mp rfl]⟩
  | false =>
    obtain ⟨d,d_,last_⟩ := step (show (core.str.traits.PartialEqStr.eq t b >>= _) = ok r from run)
    rw [← got last_]
    have no : ¬ t = a := fun h => by simpa using c_.mpr h
    exact ⟨rfl,by simp [no,str_eq d_]⟩

/-- A name goes to the list if it is new. -/
theorem kept_is {v : alloc.vec.Vec String} {x : String} {γ β : Type} {i : γ} {r : ControlFlow (γ × alloc.vec.Vec String) β} {b}
    (has : core.slice.Slice.contains alloc.string.String.Insts.CoreCmpPartialEqString (alloc.vec.Vec.deref v) x = ok b)
    (run : (if b then ok (ControlFlow.cont (i,v)) else do
        let s ← alloc.string.String.Insts.CoreCloneClone.clone x
        let w ← alloc.vec.Vec.push v s
        ok (ControlFlow.cont (i,w))) = ok r) : ∃ w, r = .cont (i,w) ∧ ((w = v ∧ x ∈ v.val) ∨ (x ∉ v.val ∧ w.val = v.val ++ [x])) := by
  have has := has_is has
  have whole : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  rw [whole] at has
  cases b with
  | true => exact ⟨v,(got (show ok (ControlFlow.cont (i,v)) = ok r from run)).symm,.inl ⟨rfl,has.mp rfl⟩⟩
  | false =>
    obtain ⟨s,s_,run1⟩ := step (show (alloc.string.String.Insts.CoreCloneClone.clone x >>= _) = ok r from run)
    obtain ⟨w,w_,run2⟩ := step run1
    refine ⟨w,(got run2).symm,.inr ⟨fun m => by simpa using has.mpr m,?_⟩⟩
    rw [pushed w_,clone_is s_]

/-- What `collect` puts into a vector. -/
theorem collected {T I : Type} {it : Iterator I T} {i : I} {v} (run : Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) i = ok v) :
    alloc.vec.FromIteratorVec.iterToList it i [] = ok v.val := by
  simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at run
  obtain ⟨l,l_,last_⟩ := step run
  split at last_
  · rw [← got last_,l_]; simp
  · simp at last_

/-- Segments that are asked for. -/
theorem asked_is {asked : Slice String} {names names' : alloc.vec.Vec String} (h : Titles names.val) (run : groups_loop0_loop0 ⟨asked,0⟩ names = ok names') :
    Titles names'.val ∧ ∀ n ∈ names.val, n ∈ names'.val := by
  unfold groups_loop0_loop0 at run
  refine rounds (left := fun x => asked.val.length-x.1.i) (keeps := fun x => x.1.slice = asked ∧ Titles x.2.val ∧ ∀ n ∈ names.val, n ∈ x.2.val)
    (post := fun r => Titles r.val ∧ ∀ n ∈ names.val, n ∈ r.val) ?_ ?_ _ _ ⟨rfl,h,fun _ m => m⟩ run
  · rintro ⟨it,v⟩ ⟨it',v'⟩ ⟨sl,t,sub⟩ one
    change groups_loop0_loop0.body _ _ = _ at one
    unfold groups_loop0_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases next_is next with ⟨rfl,_⟩ | ⟨x,rfl,x_,sl',i'⟩
    · simp at one1
    have sl : it.slice = asked := sl
    rw [sl] at x_
    have less : it.i < asked.val.length := (List.getElem?_eq_some_iff.mp x_).1
    have i' : it1.i = it.i+1 := i'
    obtain ⟨u,u_,one2⟩ := step one1
    obtain ⟨c,c_,one3⟩ := step one2
    obtain ⟨⟨it2,d⟩,d_,one4⟩ := step one3
    obtain ⟨rfl,text⟩ := either_is c_ d_
    cases d with
    | true =>
      obtain ⟨rfl,rfl⟩ : it2 = it' ∧ v = v' := by simpa using got (show ok _ = ok _ from one4)
      exact ⟨⟨sl'.trans sl,t,sub⟩,by have i' : it2.i = it.i+1 := i'; change asked.val.length-it2.i < asked.val.length-it.i; omega⟩
    | false =>
      obtain ⟨b,b_,one5⟩ := step (show (core.slice.Slice.contains _ _ _ >>= _) = ok _ from one4)
      obtain ⟨w,w_,cases_⟩ := kept_is b_ one5
      obtain ⟨rfl,rfl⟩ : it' = it2 ∧ v' = w := by simpa using w_
      refine ⟨⟨sl'.trans sl,?_⟩,by have i' : it'.i = it.i+1 := i'; change asked.val.length-it'.i < asked.val.length-it.i; omega⟩
      rcases cases_ with ⟨rfl,_⟩ | ⟨fresh,e⟩
      · exact ⟨t,sub⟩
      · have ne : x ≠ "__TEXT" := fun h => by
          have : u = toStr "__TEXT" := Slice.eq_iff .. |>.mpr ((as_is u_).symm.trans (text_name.mpr h))
          simpa using text.mpr (.inl this)
        show Titles v'.val ∧ ∀ n ∈ names.val, n ∈ v'.val
        rw [e]
        exact ⟨t.add fresh ne (by rw [as_is u_]; exact u.property),fun n m => List.mem_append_left _ (sub n m)⟩
  · rintro ⟨it,v⟩ r ⟨sl,t,sub⟩ one
    change groups_loop0_loop0.body _ _ = _ at one
    unfold groups_loop0_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases next_is next with ⟨rfl,_⟩ | ⟨x,rfl,x_,sl',i'⟩
    · obtain rfl : v = r := by simpa using got one1
      exact ⟨t,sub⟩
    · obtain ⟨u,u_,one2⟩ := step one1
      obtain ⟨c,c_,one3⟩ := step one2
      obtain ⟨⟨it2,d⟩,d_,one4⟩ := step one3
      cases d with
      | true => simpa using got (show ok _ = ok _ from one4)
      | false =>
        obtain ⟨b,b_,one5⟩ := step (show (core.slice.Slice.contains _ _ _ >>= _) = ok _ from one4)
        obtain ⟨w,w_,_⟩ := kept_is b_ one5
        simp at w_

/-! ## The groups -/

theorem link_name {s : String} : bytes s = (toStr "__LINKEDIT").val ↔ s = "__LINKEDIT" := by
  have lit : bytes "__LINKEDIT" = (toStr "__LINKEDIT").val := by decide +kernel
  rw [← lit]; exact ⟨bytes_inj,fun h => by rw [h]⟩

/-- **What `groups` does**: a segment has the sections with its name, in their order, and every section has a segment. -/
structure Grouped (secs : List bald_macho_core.OutSec) (order : List bald_macho_ids.OutputSectionId) (g : Groups) : Prop where
  text : g.text.val = order.filter fun i => decide (named secs i = (toStr "__TEXT").val)
  names : Titles g.names.val
  data : List.Forall₂ (fun n m => m.val = order.filter fun i => decide (named secs i = bytes n)) g.names.val g.data.val
  all : ∀ i ∈ order, named secs i = (toStr "__TEXT").val ∨ ∃ n ∈ g.names.val, named secs i = bytes n

theorem named_is {secs : Slice bald_macho_core.OutSec} {i : bald_macho_ids.OutputSectionId} {s} (run : Slice.index_usize secs (UScalar.cast .Usize i) = ok s) :
    named secs.val i = bytes s.segname := by
  have := indexed run
  rw [wide] at this
  unfold named; rw [this]; rfl

theorem ne_is {s : String} {t : Str} {b} (run : core.cmp.impls.PartialEqShared.ne alloc.string.String.Insts.CoreCmpPartialEqStr s t = ok b) : b = true ↔ bytes s ≠ t.val := by
  change alloc.string.String.Insts.CoreCmpPartialEqStr.ne s t = ok b at run
  unfold alloc.string.String.Insts.CoreCmpPartialEqStr.ne alloc.string.String.Insts.CoreCmpPartialEqStr.eq at run
  simp only [bind_ok] at run
  rw [← got run]; simp

theorem lent {α : Type} {v : alloc.vec.Vec α} {m : Slice α} {back} (run : lift (alloc.vec.Vec.deref_mut v) = ok (m,back)) : m.val = v.val ∧ ∀ s, (back s).val = s.val := by
  have run := got run
  unfold alloc.vec.Vec.deref_mut at run
  obtain ⟨rfl,rfl⟩ : _ = m ∧ _ = back := by simpa using run
  exact ⟨rfl,fun s => rfl⟩

theorem rank_ok (t : Str) : ∃ r, bald_macho_core.seg_rank t = ok r := by
  unfold bald_macho_core.seg_rank core.str.traits.PartialEqStr.eq
  simp only [bind_ok]
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- Sorting only changes the order. -/
theorem sorted_is {s t : Slice String} (run : alloc.slice.Slice.sort_by_key groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32 core.cmp.OrdU32 s () = ok t)
    (short : ∀ x ∈ s.val, (bytes x).length ≤ Std.Usize.max) : t.val.Perm s.val := by
  have rank : ∀ x ∈ s.val, ∃ r : Std.U32, groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32.call_mut () x = ok (r,()) := by
    intro x m
    unfold groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32.call_mut
    obtain ⟨t,t_⟩ : ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x = ok t := ⟨_,dite_eq_left (short x m)⟩
    obtain ⟨r,r_⟩ := rank_ok t
    exact ⟨r,by simp only [t_,r_,bind_ok]⟩
  let key : String → Nat := fun x => match (groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32.call_mut () x).match with | .ok (r,_) => r.val | _ => 0
  have order : bald_par.sort.Order (fun a b => do
      let (x,_) ← groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32.call_mut () a
      let (y,_) ← groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32.call_mut () b
      core.cmp.OrdU32.cmp x y) s.val (fun a b => decide (key a < key b)) := by
    have same : ∀ x ∈ s.val, ∃ r : Std.U32, groups.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringU32.call_mut () x = ok (r,()) ∧ key x = r.val := by
      intro x m
      obtain ⟨r,r_⟩ := rank x m
      exact ⟨r,r_,by simp only [key,r_]; rfl⟩
    refine ⟨fun a ha b hb => ?_,fun a ha b hb h => ?_,fun a ha b hb c hc h h' => ?_⟩
    · obtain ⟨x,x_,kx⟩ := same a ha
      obtain ⟨y,y_,ky⟩ := same b hb
      refine ⟨compare x.val y.val,?_,?_⟩
      · simp only [x_,y_,bind_ok,uncurry]
      · show _ ↔ decide (key a < key b) = true
        rw [kx,ky,decide_eq_true_iff,Nat.compare_eq_lt]
    · simp only [decide_eq_true_iff,decide_eq_false_iff_not] at *; omega
    · simp only [decide_eq_false_iff_not] at *; omega
  obtain ⟨out,made,out_⟩ := ParLaws.stable_ok order
  unfold alloc.slice.Slice.sort_by_key at run
  obtain rfl := got (made.symm.trans run)
  rw [out_]; exact List.mergeSort_perm ..

theorem groups_is {secs : Slice bald_macho_core.OutSec} {order : Slice bald_macho_ids.OutputSectionId} {asked : Slice String} {g : Groups}
    (inside : ∀ i ∈ order.val, i.val < secs.val.length) (run : groups secs order asked = ok (.Ok g)) : Grouped secs.val order.val g := by
  unfold groups groups_loop0 at run
  obtain ⟨it0,begin_,run⟩ := step run
  obtain rfl : (⟨order,0⟩ : core.slice.iter.Iter _) = it0 := got begin_
  refine rounds (left := fun x => order.val.length-x.1.i)
    (keeps := fun x => x.1.slice = order ∧ Titles x.2.val ∧ ∀ i ∈ order.val.take x.1.i, named secs.val i = (toStr "__TEXT").val ∨ ∃ n ∈ x.2.val, named secs.val i = bytes n)
    (post := fun r => ∀ g, r = .Ok g → Grouped secs.val order.val g) ?_ ?_ _ _ ⟨rfl,⟨by simp,by simp,by simp⟩,by simp⟩ run g rfl
  · rintro ⟨it,v⟩ ⟨it',v'⟩ ⟨sl,t,all⟩ one
    change groups_loop0.body _ _ _ _ _ _ = _ at one
    unfold groups_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases next_is next with ⟨rfl,_⟩ | ⟨x,rfl,x_,sl',i'⟩
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨_,_,one3⟩ := step one2
      obtain ⟨⟨_,_⟩,_,one4⟩ := step one3
      obtain ⟨_,_,one5⟩ := step one4
      obtain ⟨_,_,one6⟩ := step one5
      obtain ⟨_,_,one7⟩ := step one6
      obtain ⟨_,_,one8⟩ := step one7
      obtain ⟨_,_,one9⟩ := step one8
      simp at one9
    have sl : it.slice = order := sl
    rw [sl] at x_
    have less : it.i < order.val.length := (List.getElem?_eq_some_iff.mp x_).1
    have i' : it1.i = it.i+1 := i'
    obtain ⟨n,n_,one2⟩ := step one1
    obtain rfl : UScalar.cast .Usize x = n := got n_
    obtain ⟨s,s_,one3⟩ := step one2
    obtain ⟨u,u_,one4⟩ := step one3
    obtain ⟨c,c_,one5⟩ := step one4
    obtain ⟨⟨it2,d⟩,d_,one6⟩ := step one5
    obtain ⟨rfl,_⟩ := either_is c_ d_
    cases d with
    | true => simpa using got (show ok _ = ok _ from one6)
    | false =>
    obtain ⟨e,e_,one7⟩ := step (show (core.cmp.impls.PartialEqShared.ne _ _ _ >>= _) = ok _ from one6)
    have e_ := ne_is e_
    have own := named_is s_
    have grow : ∀ {w : List String}, (∀ n ∈ v.val, n ∈ w) → (bytes s.segname = (toStr "__TEXT").val ∨ s.segname ∈ w) →
        ∀ i ∈ order.val.take (it.i+1), named secs.val i = (toStr "__TEXT").val ∨ ∃ n ∈ w, named secs.val i = bytes n := by
      intro w sub mine i m
      rw [List.take_add_one,x_] at m
      rcases List.mem_append.mp m with m | m
      · rcases all i m with a | ⟨n,n_,a⟩
        · exact .inl a
        · exact .inr ⟨n,sub n n_,a⟩
      · obtain rfl : i = x := by simpa using m
        rcases mine with a | a
        · exact .inl (own.trans a)
        · exact .inr ⟨_,a,own⟩
    cases e with
    | false =>
      obtain ⟨rfl,rfl⟩ : it2 = it' ∧ v = v' := by simpa using got (show ok _ = ok _ from one7)
      refine ⟨⟨sl'.trans sl,t,?_⟩,by have i' : it2.i = it.i+1 := i'; change order.val.length-it2.i < order.val.length-it.i; omega⟩
      rw [i']
      exact grow (fun _ m => m) (.inl (by by_contra h; simpa using e_.mpr h))
    | true =>
      obtain ⟨b,b_,one8⟩ := step (show (core.slice.Slice.contains _ _ _ >>= _) = ok _ from one7)
      obtain ⟨w,w_,cases_⟩ := kept_is b_ one8
      obtain ⟨rfl,rfl⟩ : it' = it2 ∧ v' = w := by simpa using w_
      refine ⟨⟨sl'.trans sl,?_⟩,by have i' : it'.i = it.i+1 := i'; change order.val.length-it'.i < order.val.length-it.i; omega⟩
      show Titles v'.val ∧ ∀ i ∈ order.val.take it'.i, _
      rw [i']
      rcases cases_ with ⟨rfl,m⟩ | ⟨fresh,e⟩
      · exact ⟨t,grow (fun _ m => m) (.inr m)⟩
      · rw [e]
        exact ⟨t.add fresh (fun h => e_.mp rfl (text_name.mpr h)) (by rw [as_is u_]; exact u.property),grow (fun _ m => List.mem_append_left _ m) (.inr (by simp))⟩
  · rintro ⟨it,v⟩ r ⟨sl,t,all⟩ one g rfl
    change groups_loop0.body _ _ _ _ _ _ = _ at one
    unfold groups_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases next_is next with ⟨rfl,past⟩ | ⟨x,rfl,x_,sl',i'⟩
    · obtain ⟨it2,begin2,one2⟩ := step one1
      obtain rfl : (⟨asked,0⟩ : core.slice.iter.Iter _) = it2 := got begin2
      obtain ⟨names,names_,one3⟩ := step one2
      obtain ⟨t,sub⟩ := asked_is t names_
      obtain ⟨⟨m,back⟩,lent,one4⟩ := step one3
      obtain ⟨m1,m2⟩ := MachoGroups.lent lent
      obtain ⟨sorted,sort_,one5⟩ := step one4
      obtain ⟨text,text_,one6⟩ := step one5
      obtain ⟨it3,begin3,one7⟩ := step one6
      obtain ⟨mp,mp_,one8⟩ := step one7
      obtain ⟨data,data_,one9⟩ := step one8
      obtain rfl := core.result.Result.Ok.inj (ControlFlow.done.inj (got one9))
      have perm : (back sorted).val.Perm names.val := by rw [m2,← m1]; exact sorted_is sort_ (by rw [m1]; exact t.short)
      have whole : (alloc.vec.Vec.deref (back sorted)).val = (back sorted).val := by simp [alloc.vec.Vec.deref]
      obtain rfl : (⟨alloc.vec.Vec.deref (back sorted),0⟩ : core.slice.iter.Iter _) = it3 := got begin3
      obtain rfl := got mp_
      obtain ⟨ys,ys_,made⟩ := mapped (by
        intro x y g h
        simp only [groups.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3StringVecOutputSectionId] at h
        unfold groups.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3StringVecOutputSectionId.call_mut at h
        obtain ⟨_,_,h1⟩ := step h
        obtain ⟨_,_,h2⟩ := step h1
        exact (Prod.mk.inj (got h2)).2.symm) 0 [] _ (collected data_)
      rw [List.reverse_nil,List.nil_append] at ys_
      subst ys_
      rw [List.drop_zero,whole] at made
      refine ⟨?_,⟨perm.nodup_iff.mpr t.once,fun m => t.other (perm.mem_iff.mp m),fun a m => t.short a (perm.mem_iff.mp m)⟩,made.imp ?_,?_⟩
      · exact of_segment_is inside text_
      · intro n m h
        simp only [groups.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3StringVecOutputSectionId] at h
        unfold groups.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3StringVecOutputSectionId.call_mut at h
        obtain ⟨a,a_,h1⟩ := step h
        obtain ⟨b,b_,h2⟩ := step h1
        obtain rfl := (Prod.mk.inj (got h2)).1
        have := of_segment_is inside b_
        rw [← as_is a_] at this
        exact this
      · intro i m
        have at_ := (List.take_of_length_le (Nat.le_trans (Nat.le_of_eq (by rw [show it.slice = order from sl])) past)).symm
        rcases all i (at_ ▸ m) with a | ⟨n,n_,a⟩
        · exact .inl a
        · exact .inr ⟨n,perm.mem_iff.mpr (sub n n_),a⟩
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨_,_,one3⟩ := step one2
      obtain ⟨_,_,one4⟩ := step one3
      obtain ⟨_,_,one5⟩ := step one4
      obtain ⟨⟨_,d⟩,_,one6⟩ := step one5
      cases d with
      | true => simpa using got (show ok _ = ok _ from one6)
      | false =>
      obtain ⟨e,_,one7⟩ := step (show (core.cmp.impls.PartialEqShared.ne _ _ _ >>= _) = ok _ from one6)
      cases e with
      | false => simpa using got (show ok _ = ok _ from one7)
      | true =>
      obtain ⟨b,b_,one8⟩ := step (show (core.slice.Slice.contains _ _ _ >>= _) = ok _ from one7)
      obtain ⟨w,w_,_⟩ := kept_is b_ one8
      simp at w_

#print axioms groups_is
end MachoGroups
