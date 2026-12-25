import LookupNames

/-! The names, offsets, hashes and rows of the dynamic symbols in a link with many of them (`name_in_parallel`): the same as in a small one.
Several workers write the names and hashes, each a run of them. `append_parts` in `bald-fill-regions` puts the parts behind each other. It has a model that
makes the calls in turn. That is its contract: a call gets only its own part of the memory, and has to fill it. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator (Iterator.Yields)
open bald_layout_dyn_info
open bald_layout_types (DynsymMap DynStringOffset DynamicSymbolHash)
open bald_input_types (GlobalId DynamicSymbolId)
open PartialLoop (Gives)
open SymbolNames (at_ closed rowAt symbol Base split)
open LookupNames (Joined numbered)
namespace ParallelNames
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The hash that the table keeps for a name. -/
def Hashed (style : bald_args_elf.HashStyle) (label : Slice Std.U8) (h : DynamicSymbolHash) : Prop :=
  bald_layout_dyn_common.dynamic_symbol_hashes (σ := σ) label style = ok (h.elf,h.gnu)

abbrev joined_ (names : List (Slice Std.U8)) : List Std.U8 := names.flatMap fun n => closed n.val

theorem item_ {T : Type} (s : Slice T) (n : Nat) (m : Std.Usize) (m_ : m.val = n) :
    (s.val.drop n = [] ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,n⟩,m⟩ = ok (none,⟨⟨s,n⟩,m⟩)) ∨
    ∃ x m', s.val[n]? = some x ∧ m'.val = n+1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,n⟩,m⟩ = ok (some (m,x),⟨⟨s,n+1⟩,m'⟩) := by
  cases rest : s.val.drop n with
  | nil =>
    have := LoopRounds.noItem s n rest
    left
    refine ⟨rfl,?_⟩
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,bind_ok,uncurry]
  | cons x xs =>
    have := (LoopRounds.item s n x xs rest).1
    have here : s.val[n]? = some x := by
      have first : (s.val.drop n)[0]? = some x := by rw [rest]; rfl
      rw [List.getElem?_drop] at first; exact first
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have wide := s.property
    obtain ⟨m',a0,b0,v0⟩ := Straight.plusSize m 1#usize (by simp; omega)
    right
    refine ⟨x,m',here,by rw [v0,m_]; rfl,?_⟩
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,a0,b0,lift,bind_ok,uncurry]

theorem taken {T : Type} {l : List T} {n : Nat} {x : T} (here : l[n]? = some x) : l.take (n+1) = l.take n ++ [x] := by
  rw [List.take_add_one,here]; rfl

theorem all_taken {T : Type} {l : List T} {n : Nat} (none_ : l.drop n = []) : l.take n = l :=
  List.take_of_length_le (List.drop_eq_nil_iff.mp none_)

/-- One worker writes its names and their hashes, or fails. -/
theorem run_filled (names : Slice (Slice Std.U8)) (style : bald_args_elf.HashStyle) (a b : Nat) :
    Gives (dynsym.fill_run (σ := σ) names style ([],a) ([],b)) fun r =>
      List.Forall₂ (Hashed (σ := σ) style) names.val r.1.1 ∧ r.1.2 = joined_ names.val := by
  unfold dynsym.fill_run
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,bind_tc_ok]
  refine Gives.step fun ⟨hs,bs,_,_⟩ ran => ?_
  have both : List.Forall₂ (Hashed (σ := σ) style) names.val hs.1 ∧ bs.1 = joined_ names.val := by
    unfold dynsym.fill_run_loop at ran
    refine Gives.loops (inv := fun q => ∃ (n : Nat) (m : Std.Usize), q.1 = ⟨⟨names,n⟩,m⟩ ∧ m.val = n ∧
        List.Forall₂ (Hashed (σ := σ) style) (names.val.take n) q.2.2.2.1.1 ∧ q.2.2.2.2.1 = joined_ (names.val.take n))
      (post := fun r => List.Forall₂ (Hashed (σ := σ) style) names.val r.1.1 ∧ r.2.1.1 = joined_ names.val) ?_
      ⟨0,0#usize,rfl,rfl,by simp,by simp⟩ _ ran
    rintro ⟨it,b1,b2,hs,bs⟩ ⟨n,m,rfl,m_,hs_,bs_⟩
    dsimp only at hs_ bs_
    unfold dynsym.fill_run_loop.body
    rcases item_ names n m m_ with ⟨rest,next⟩ | ⟨x,m',here,m'_,next⟩
    · simp only [next,bind_ok,uncurry]
      rw [all_taken rest] at hs_ bs_
      exact Gives.ret ⟨hs_,bs_⟩
    · simp only [next,bind_ok,uncurry,lift]
      try refine Gives.step (m := (_ + _ : Result Std.Usize)) fun _ _ => ?_
      refine Gives.step fun ahead _ => Gives.step fun it same => ?_
      obtain rfl : ⟨⟨names,n+1⟩,m'⟩ = it := by
        cases ahead <;> simpa [bald_parallel_write.prefetch_read] using same
      refine Gives.step fun p1 one => Gives.step fun p2 two => Gives.step fun pair hashed => Gives.step fun h made =>
        Gives.step fun p3 three => Gives.ret ⟨n+1,m',rfl,m'_,?_⟩
      have one : p1.1.1 = bs.1 ++ x.val := by
        unfold bald_fill_regions.Region.extend_from_slice at one
        split at one
        · obtain rfl := (show _ = p1 by simpa using one); rfl
        · simp at one
      have two : p2.1.1 = p1.1.1 ++ [0#u8] := by
        unfold bald_fill_regions.Region.push at two
        split at two
        · obtain rfl := (show _ = p2 by simpa using two); rfl
        · simp at two
      have three : p3.1.1 = hs.1 ++ [h] := by
        unfold bald_fill_regions.Region.push at three
        split at three
        · obtain rfl := (show _ = p3 by simpa using three); rfl
        · simp at three
      obtain rfl : (⟨pair.1,pair.2⟩ : DynamicSymbolHash) = h := by
        simpa [core.convert.IntoFrom.into,DynamicSymbolHash.Insts.CoreConvertFromPairU32U32.from,uncurry] using made
      dsimp only
      rw [taken here,two,one,three,bs_]
      exact ⟨List.rel_append hs_ (.cons hashed .nil),by simp [joined_,closed]⟩
  simp only [uncurry]
  refine Gives.step fun f f_ => Gives.step fun g g_ => Gives.ret ?_
  have f_ : f.1 = hs.1 := by
    unfold bald_fill_regions.Region.finish at f_
    split at f_
    · obtain rfl := (show _ = f by simpa using f_); rfl
    · simp at f_
  have g_ : g.1 = bs.1 := by
    unfold bald_fill_regions.Region.finish at g_
    split at g_
    · obtain rfl := (show _ = g by simpa using g_); rfl
    · simp at g_
  dsimp only
  rw [f_,g_]
  exact both

/-- Cutting the names into runs keeps each one, in order. -/
theorem cut {T : Type} : ∀ (k : Nat) (it : core.slice.iter.Chunks T), it.rest.val.length ≤ k →
    ∃ xs : List (Slice T), Iterator.Yields (core.iter.traits.iterator.IteratorChunks T) it xs ∧ xs.flatMap (·.val) = it.rest.val ∧ xs.length ≤ it.rest.val.length := by
  intro k
  induction k with
  | zero =>
    intro it le
    have none_ : it.rest.val = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨[],.nil (t := it) ?_,by simp [none_],by simp⟩
    change core.slice.iter.IteratorChunks.next it = _
    unfold core.slice.iter.IteratorChunks.next
    simp [none_]
  | succ k ih =>
    intro it le
    by_cases none_ : it.rest.val = []
    · refine ⟨[],.nil (t := it) ?_,by simp [none_],by simp⟩
      change core.slice.iter.IteratorChunks.next it = _
      unfold core.slice.iter.IteratorChunks.next
      simp [none_]
    · obtain ⟨r,run,s,s_,_,_,_,whole,less⟩ := Straight.result (core.slice.iter.IteratorChunks.next.spec it none_)
      obtain ⟨xs,yields,eq,short⟩ := ih r.2 (by omega)
      refine ⟨s :: xs,.cons (t := r.2) ?_ yields,by simp [eq,whole],by simp; omega⟩
      change core.slice.iter.IteratorChunks.next it = _
      rw [run,← s_]

/-- The offsets of the first names, where they fit in 32 bits. -/
def Rightly (names : List (Slice Std.U8)) (start : Nat) (offs : List DynStringOffset) : Prop :=
  ∀ (i : Nat) o, offs[i]? = some o → start + (joined_ (names.take i)).length < 2^32 → at_ o = start + (joined_ (names.take i)).length

/-- Where the names go. -/
theorem places (names : Slice (Slice Std.U8)) (start : Std.Usize) :
    Gives (dynsym.place_names names start) fun r => r.1.val.length = names.val.length ∧ Rightly names.val start.val r.1.val := by
  unfold dynsym.place_names
  refine Gives.step fun zero _ => Gives.step fun blank blank_ => ?_
  have size : blank.val.length = names.val.length := by
    obtain ⟨v,run,v_⟩ := Straight.result (alloc.vec.from_elem_global_spec DynStringOffset.Insts.CoreCloneClone zero (Slice.len names) (by first | rfl | simp [DynStringOffset.Insts.CoreCloneClone,DynStringOffset.Insts.CoreCloneClone.clone]))
    rw [run] at blank_
    obtain rfl : v = blank := by simpa using blank_
    simp [v_]
  simp only [lift,bind_ok,bind_tc_ok,alloc.vec.Vec.deref_mut,core.slice.Slice.iter_mut,core.iter.traits.iterator.Iterator.zip.trait_default_mut,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  refine Gives.step fun ⟨next,z⟩ ran => Gives.ret ?_
  show z.fst.slice.val.length = _ ∧ Rightly names.val start.val z.fst.slice.val
  unfold dynsym.place_names_loop at ran
  refine Gives.loops (inv := fun q => ∃ (n : Nat) (offs : List DynStringOffset), q.1 = ⟨⟨blank.slice,n⟩,⟨names,n⟩⟩ ∧ n ≤ names.val.length ∧ offs.length = n ∧
      (start.val + (joined_ (names.val.take n)).length < 2^32 → q.2.2.val = start.val + (joined_ (names.val.take n)).length) ∧ Rightly names.val start.val offs ∧
      ∀ z, z.fst.slice.val.length = names.val.length → (q.2.1 z).fst.slice.val = offs ++ z.fst.slice.val.drop n)
    (post := fun r => r.2.fst.slice.val.length = names.val.length ∧ Rightly names.val start.val r.2.fst.slice.val) ?_
    ⟨0,[],rfl,Nat.zero_le _,rfl,by simp,by simp [Rightly],by simp⟩ _ ran
  rintro ⟨it,back,next⟩ ⟨n,offs,rfl,le,count,next_,was,back_⟩
  dsimp only at next_ back_
  unfold dynsym.place_names_loop.body
  have whole : blank.slice.val.length = names.val.length := size
  by_cases lt : n < names.val.length
  · have x_ := List.getElem?_eq_getElem lt
    generalize names.val[n] = x at x_
    obtain ⟨v,later,a,later_⟩ : ∃ v later, core.slice.iter.IteratorIterMut.next (T := DynStringOffset) ⟨blank.slice,n⟩ = ok (some v,⟨blank.slice,n+1⟩,later) ∧
        ∀ it x, later it (some x) = { it with slice := it.slice.setAtNat n x } := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_left (by simpa [whole] using lt)]
      exact ⟨_,_,rfl,fun _ _ => rfl⟩
    have rest : names.val.drop n = x :: names.val.drop (n+1) := by
      obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp x_
      rw [List.drop_eq_getElem_cons h,e]
    have b := (LoopRounds.item names n x _ rest).1
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut,a,b,core.iter.traits.iterator.IteratorSliceIter,core.iter.traits.iterator.IteratorSliceIterMut,bind_ok,bind_tc_ok,uncurry,Option.map_some,later_]
    refine Gives.step fun o placed => ?_
    have o_ : next.val < 2^32 → at_ o = next.val := by
      intro small
      unfold DynStringOffset.from_usize_unchecked at placed
      have placed : UScalar.cast .U32 next = o := by
        first
        | simpa [lift] using placed
        | simp only [lift,bind_ok,bind_tc_ok] at placed
          obtain ⟨_,_,placed⟩ := PartialLoop.bound placed
          simpa using placed
      subst placed
      show (UScalar.cast .U32 next : Std.U32).val = next.val
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
    have more : (joined_ (names.val.take (n+1))).length = (joined_ (names.val.take n)).length + (x.val.length + 1) := by
      rw [taken x_]; simp [closed]
    have kept : Rightly names.val start.val (offs ++ [o]) := by
      intro i o' is small
      by_cases old : i < offs.length
      · rw [List.getElem?_append_left old] at is; exact was i o' is small
      · have le' := (List.getElem?_eq_some_iff.mp is).1
        simp only [List.length_append,List.length_singleton] at le'
        obtain rfl : i = n := by omega
        rw [List.getElem?_append_right (by omega),count,Nat.sub_self] at is
        obtain rfl : o = o' := by simpa using is
        rw [o_ (by rw [next_ small]; exact small),next_ small]
    have put_back : ∀ z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut DynStringOffset) (core.slice.iter.Iter (Slice Std.U8)), z.fst.slice.val.length = names.val.length →
        (back { z with fst := { z.fst with slice := z.fst.slice.setAtNat n o } }).fst.slice.val = offs ++ [o] ++ z.fst.slice.val.drop (n+1) := by
      intro z long
      rw [back_ _ (by simpa [Slice.setAtNat] using long)]
      have : (z.fst.slice.setAtNat n o).val.drop n = o :: z.fst.slice.val.drop (n+1) := by
        simp only [Slice.setAtNat,Slice.from_val]
        rw [List.drop_eq_getElem_cons (by simp; omega),List.drop_set_of_lt (by omega)]
        simp
      simp [this]
    have cap : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
    have wide := x.property
    have sum : ∀ w : Std.Usize, (start.val + (joined_ (names.val.take (n+1))).length < 2^32 → w.val = next.val + (x.val.length + 1)) →
        ∃ (n' : Nat) (offs' : List DynStringOffset),
          (⟨⟨blank.slice,n+1⟩,⟨names,n+1⟩⟩ : core.iter.adapters.zip.Zip (core.slice.iter.IterMut DynStringOffset) (core.slice.iter.Iter (Slice Std.U8))) =
            ⟨⟨blank.slice,n'⟩,⟨names,n'⟩⟩ ∧ n' ≤ names.val.length ∧ offs'.length = n' ∧
          (start.val + (joined_ (names.val.take n')).length < 2^32 → w.val = start.val + (joined_ (names.val.take n')).length) ∧ Rightly names.val start.val offs' ∧
          ∀ z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut DynStringOffset) (core.slice.iter.Iter (Slice Std.U8)), z.fst.slice.val.length = names.val.length →
            (back { z with fst := { z.fst with slice := z.fst.slice.setAtNat n o } }).fst.slice.val = offs' ++ z.fst.slice.val.drop n' :=
      fun w w_ => ⟨n+1,offs ++ [o],rfl,lt,by simp [count],fun small => by rw [w_ small,next_ (by omega),more]; omega,kept,put_back⟩
    by_cases room : start.val + (joined_ (names.val.take (n+1))).length < 2^32
    · have nx := next_ (by omega)
      obtain ⟨u,a0,b0,v0⟩ := Straight.plusSize (Slice.len x) 1#usize (by simp; omega)
      have v0 : u.val = x.val.length + 1 := by simpa using v0
      obtain ⟨w,a1,b1,v1⟩ := Straight.plusSize next u (by omega)
      simp only [a0,b0,a1,b1,lift,bind_ok,bind_tc_ok]
      exact Gives.ret (sum w fun _ => by rw [v1,v0])
    · try simp only [lift,bind_ok,bind_tc_ok]
      first
      | exact Gives.ret (sum _ fun small => absurd small room)
      | exact Gives.step fun _ _ => Gives.step fun w _ => Gives.ret (sum w fun small => absurd small room)
  · have a : core.slice.iter.IteratorIterMut.next (T := DynStringOffset) ⟨blank.slice,n⟩ = ok (none,⟨blank.slice,n⟩,fun it _ => it) := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_right (by simpa [whole] using lt)]
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut,a,core.iter.traits.iterator.IteratorSliceIterMut,bind_ok,bind_tc_ok,uncurry]
    refine Gives.ret ?_
    have all_ := back_ ⟨⟨blank.slice,n⟩,⟨names,n⟩⟩ whole
    have none_ : blank.slice.val.drop n = [] := List.drop_eq_nil_of_le (by omega)
    dsimp only at all_ ⊢
    rw [all_,none_,List.append_nil]
    exact ⟨by omega,was⟩

/-- All runs together give every name and its hash, in order. -/
theorem appended {offs : alloc.vec.Vec DynStringOffset × Std.Usize} (par : bald_par.Par) (runs : Slice (Slice (Slice Std.U8))) (style : bald_args_elf.HashStyle)
    (table : alloc.vec.Vec Std.U8) (copies : core.clone.Clone (core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Slice (Slice Std.U8)))) dynsym.name_in_parallel.closure)) :
    Gives (bald_fill_regions.append_parts (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter (Slice (Slice Std.U8))))
        dynsym.name_in_parallel.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5Shared6SliceShared7SliceU8PairUsizeUsize) copies
        (dynsym.NameRuns.Insts.Bald_fill_regionsFillPairDynamicSymbolHashU8 (σ := σ)) par (alloc.vec.Vec.new DynamicSymbolHash,table)
        ⟨⟨⟨runs,0⟩,0#usize⟩,offs⟩ ⟨runs,style⟩) fun r =>
      List.Forall₂ (Hashed (σ := σ) style) (runs.val.flatMap (·.val)) r.1.val ∧ r.2.val = table.val ++ joined_ (runs.val.flatMap (·.val)) := by
  unfold bald_fill_regions.append_parts
  refine Gives.loops (inv := fun q => ∃ (n : Nat) (m : Std.Usize) (f : dynsym.name_in_parallel.closure), q.1 = ⟨⟨⟨runs,n⟩,m⟩,f⟩ ∧ m.val = n ∧ q.2.1.val = n ∧
      List.Forall₂ (Hashed (σ := σ) style) ((runs.val.take n).flatMap (·.val)) q.2.2.1.val ∧ q.2.2.2.val = table.val ++ joined_ ((runs.val.take n).flatMap (·.val))) ?_
    ⟨0,0#usize,offs,rfl,rfl,rfl,by simp [alloc.vec.Vec.new],by simp⟩
  rintro ⟨it,k,hs,bs⟩ ⟨n,m,f,rfl,m_,k_,hs_,bs_⟩
  dsimp only at k_ hs_ bs_ ⊢
  simp only [core.iter.traits.iterator.IteratorMap,core.iter.adapters.map.Map.next,core.iter.traits.iterator.IteratorEnumerate]
  rcases item_ runs n m m_ with ⟨rest,next⟩ | ⟨x,m',here,m'_,next⟩
  · simp only [next,bind_ok,uncurry]
    rw [all_taken rest] at hs_ bs_
    exact Gives.ret ⟨hs_,bs_⟩
  · simp only [next,bind_ok,uncurry]
    refine Gives.step fun ⟨item,it'⟩ stepped => ?_
    obtain ⟨⟨size,f'⟩,_,stepped⟩ := PartialLoop.bound stepped
    obtain ⟨rfl,rfl⟩ : some size = item ∧ _ = it' := by simpa using stepped
    refine Gives.step fun filled ran => ?_
    have ran : ∃ y, runs.val[k.val]? = some y ∧ dynsym.fill_run (σ := σ) y style ([],size.1.val) ([],size.2.val) = ok filled := by
      change dynsym.NameRuns.Insts.Bald_fill_regionsFillPairDynamicSymbolHashU8.fill _ _ _ _ = _ at ran
      unfold dynsym.NameRuns.Insts.Bald_fill_regionsFillPairDynamicSymbolHashU8.fill at ran
      obtain ⟨y,got,ran⟩ := PartialLoop.bound ran
      refine ⟨y,?_,ran⟩
      simp only [Slice.index_usize] at got
      split at got
      · simp at got
      · rename_i z eq
        obtain rfl : z = y := by simpa using got
        simpa using eq
    obtain ⟨y,y_,ran⟩ := ran
    rw [k_,here] at y_
    obtain rfl := Option.some.inj y_
    obtain ⟨a,b⟩ := run_filled x style _ _ filled ran
    obtain ⟨⟨hs',bs'⟩,_⟩ := filled
    have b : bs' = joined_ x.val := b
    change Gives (dite _ _ _) _
    split
    · refine Gives.step fun k1 up => Gives.ret ⟨n+1,m',f',rfl,m'_,?_,?_,?_⟩
      · have wide := runs.property
        have lt := (List.getElem?_eq_some_iff.mp here).1
        obtain ⟨w,run,_,w_⟩ := Straight.plusSize k 1#usize (by simp; omega)
        rw [run] at up
        obtain rfl : w = k1 := by simpa using up
        rw [w_,k_]; rfl
      · dsimp only
        rw [taken here,alloc.vec.Vec.from_val,List.flatMap_append]
        exact List.rel_append hs_ (by simpa using a)
      · dsimp only
        rw [taken here,alloc.vec.Vec.from_val,bs_,b,List.flatMap_append]
        simp
    · intro _ no; simp at no

theorem unmarked : ∀ l : List Std.U8, 64#u8 ∉ l → l.takeWhile (· ≠ 64#u8) = l
  | [], _ => rfl
  | x :: xs, no => by
    have a : x ≠ 64#u8 := fun h => no (h ▸ List.mem_cons_self)
    rw [List.takeWhile_cons_of_pos (by simpa using a),unmarked xs fun m => no (List.mem_cons_of_mem _ m)]

/-- The name that `build_large` takes from resolution is the symbol's name without its version. If no input has a versioned name, a definition of an object
has no version, which debug builds check. -/
theorem base (global : bald_resolve_types.Global (σ := σ)) (unversioned : Bool)
    (clean : unversioned = true → ∀ s w, global.def = .Section s → bald_resolve_types.Global.impl.name (σ := σ) global = ok w → 64#u8 ∉ w.val) :
    Gives (dynsym.base_name (σ := σ) global unversioned) fun r => ∃ whole, bald_resolve_types.Global.impl.name (σ := σ) global = ok whole ∧
      r.val = whole.val.takeWhile (· ≠ 64#u8) := by
  unfold dynsym.base_name
  refine Gives.step fun whole name_ => ?_
  have cut_ : Gives (do let p ← bald_layout_dyn_common.split_symver whole; ok p.1) fun r => ∃ w, bald_resolve_types.Global.impl.name (σ := σ) global = ok w ∧
      r.val = w.val.takeWhile (· ≠ 64#u8) :=
    Gives.step fun p ran => Gives.ret ⟨whole,name_,split whole p ran⟩
  split
  · rename_i un
    refine Gives.step fun b b_ => ?_
    split
    · rename_i yes
      have own : ∃ s, global.def = .Section s := by
        cases h : global.def <;> rw [h] at b_ <;> first | exact ⟨_,rfl⟩ | (subst yes; simp at b_)
      obtain ⟨s,s_⟩ := own
      have none_ := clean un s whole s_ name_
      have same : whole.val = whole.val.takeWhile (· ≠ 64#u8) := by
        exact (unmarked _ none_).symm
      first
      | exact Gives.ret ⟨whole,name_,same⟩
      | exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ⟨whole,name_,same⟩
    · exact cut_
  · exact cut_

/-- `name_in_parallel` gives every symbol its row, its name and its hash, as `name_symbols` and `insert_participating` do in a small link. -/
theorem many_named (par : bald_par.Par) (old : dynsym.BuiltSymbols) (globals : Slice bald_resolve_types.Global) (names : Slice (Slice Std.U8)) (order : Slice GlobalId)
    (style : bald_args_elf.HashStyle) (small : order.val.length + 1 < 2^32) (count : names.val.length = order.val.length)
    (given : ∀ (i : Nat) (g : GlobalId) n, order.val[i]? = some g → names.val[i]? = some n → Base (σ := σ) globals g n.val) :
    Gives (dynsym.name_in_parallel (σ := σ) par old names order style) fun now => ∃ hashes, now.hashes = some hashes ∧
      Joined (σ := σ) globals style true old.dynstr.val order.val (names.val.map (·.val)) now.dynstr.val now.name_offsets.val hashes.val ∧
      (order.val.Nodup → ∀ (i : Nat) (g : GlobalId), order.val[i]? = some g → ∃ d, rowAt now.map g = some d ∧ symbol d = i+1) := by
  unfold dynsym.name_in_parallel
  dsimp only
  refine Gives.step fun ⟨offs,next⟩ placed => ?_
  have placed := places _ _ _ placed
  dsimp only at placed ⊢
  simp only [lift,bind_ok,bind_tc_ok,alloc.vec.Vec.reserve]
  try refine Gives.step (m := (_ - _ : Result Std.Usize)) fun _ _ => ?_
  try refine Gives.step (m := (_ <<< _ : Result Std.Usize)) fun _ _ => ?_
  try refine Gives.step (m := (_ + _ : Result Std.Usize)) fun _ _ => ?_
  refine Gives.step fun chunks chunks_ => Gives.step fun runs collected => ?_
  have rest_ : chunks.rest = names := by
    unfold core.slice.Slice.chunks at chunks_
    split at chunks_
    · obtain rfl := (show _ = chunks by simpa using chunks_); rfl
    · simp at chunks_
  have runs_ : runs.val.flatMap (·.val) = names.val := by
    obtain ⟨xs,yields,eq,short⟩ := cut _ chunks le_rfl
    obtain ⟨v,run,v_⟩ := yields.collect (short.trans chunks.rest.property)
    rw [run] at collected
    obtain rfl : v = runs := by simpa using collected
    rw [v_,eq,rest_]
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.iterator.Iterator.map.default,bind_ok,bind_tc_ok]
  refine Gives.step fun ⟨hashes,table⟩ all_ => Gives.step fun map numbered_ => Gives.ret ?_
  obtain ⟨hashes_,table_⟩ := appended par _ style _ _ _ all_
  have same : (alloc.vec.Vec.deref runs).val = runs.val := Slice.from_val _ _
  rw [same,runs_] at hashes_ table_
  refine ⟨hashes,rfl,⟨by simp [count],fun i g t is at_t => ?_,?_,⟨by simp [placed.1],fun i o is room => ?_⟩,?_⟩,numbered _ _ small _ numbered_⟩
  · rw [List.getElem?_map] at at_t
    cases n_ : names.val[i]? with
    | none => simp [n_] at at_t
    | some n => obtain rfl : n.val = t := by simpa [n_] using at_t
                exact given i g n is n_
  · dsimp only; rw [table_]; simp [joined_,List.flatMap_map]
  · have eq : (((names.val.map (·.val)).take i).flatMap closed) = joined_ (names.val.take i) := by simp [joined_,List.flatMap_map,← List.map_take]
    rw [eq,List.length_append] at room ⊢
    exact placed.2 i o is (by simpa using room)
  · simp only [ite_true]
    refine ⟨by rw [List.length_map]; exact hashes_.length_eq.symm,fun i t h at_t at_h => ?_⟩
    rw [List.getElem?_map] at at_t
    cases n_ : names.val[i]? with
    | none => simp [n_] at at_t
    | some n =>
      obtain rfl : n.val = t := by simpa [n_] using at_t
      refine ⟨n,rfl,?_⟩
      obtain ⟨a,a_⟩ := List.getElem?_eq_some_iff.mp n_
      obtain ⟨b,b_⟩ := List.getElem?_eq_some_iff.mp at_h
      have := List.Forall₂.get hashes_ a b
      show Hashed (σ := σ) style n h
      simpa [a_,b_] using this

#print axioms run_filled
#print axioms cut
#print axioms places
#print axioms base
#print axioms many_named
end ParallelNames
