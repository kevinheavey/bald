import ParallelWrite
import MarkMask
import Straight

/-! Merge items into the order of their ordinals without a sort. A bit marks each ordinal, and the rank of an item is
the number of marked ordinals below its own. Distinct ordinals give every output slot exactly one item. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_parallel_write Wasm.Marks
namespace OrdinalRanks
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev pop (w : Std.U64) : Nat := (hot w.bv).length
def pops (ws : List Std.U64) : Nat := (ws.map pop).sum

/-- Whether an ordinal is marked. -/
def on (ws : List Std.U64) (i : Nat) : Bool := (ws[i / 64]?).elim false (·.bv.getLsbD (i % 64))

/-- The marked ordinals in increasing order. -/
def held (ws : List Std.U64) : List Nat := (List.range (64 * ws.length)).filter (on ws)

/-- How many marked ordinals lie below `i`. -/
def prior (ws : List Std.U64) (i : Nat) : Nat := ((List.range i).filter (on ws)).length

private theorem inside (ws : List Std.U64) (k j : Nat) (hk : k < ws.length) (hj : j ≤ 64) :
    prior ws (64 * k + j) = prior ws (64 * k) + ((List.range j).filter ws[k].bv.getLsbD).length := by
  unfold prior
  rw [List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  refine congrArg (fun l => (List.filter (on ws) (List.range (64 * k))).length + List.length l) (List.filter_congr fun i hi => ?_)
  have := List.mem_range.mp hi
  have a : (64 * k + i) / 64 = k := by omega
  have b : (64 * k + i) % 64 = i := by omega
  simp only [Function.comp_apply,on,a,b,List.getElem?_eq_getElem hk,Option.elim_some]

private theorem words_below (ws : List Std.U64) : ∀ k, k ≤ ws.length → prior ws (64 * k) = pops (ws.take k)
  | 0,_ => rfl
  | k+1,h => by
    rw [Nat.mul_succ,inside ws k 64 h (Nat.le_refl _),words_below ws k (by omega),List.take_add_one,List.getElem?_eq_getElem h]
    simp only [pops,pop,hot,List.map_append,List.sum_append,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem held_count (ws : List Std.U64) : (held ws).length = pops ws := by
  have := words_below ws ws.length (Nat.le_refl _)
  rwa [List.take_length] at this

private theorem prior_le (ws : List Std.U64) {i : Nat} (h : i ≤ 64 * ws.length) : prior ws i ≤ pops ws := by
  rw [← held_count]
  exact ((List.range_sublist.mpr h).filter _).length_le

/-- A marked ordinal sits at its rank. -/
theorem held_rank (ws : List Std.U64) {o : Nat} (h : o ∈ held ws) : (held ws)[prior ws o]? = some o := by
  obtain ⟨lt,mark⟩ := List.mem_filter.mp h
  have lt := List.mem_range.mp lt
  obtain ⟨d,e⟩ : ∃ d, 64 * ws.length = o + (d + 1) := ⟨64 * ws.length - o - 1,by omega⟩
  unfold held prior
  rw [e,List.range_add,List.filter_append,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.range_succ_eq_map]
  simp [mark]

private theorem counted (w : Std.U64) : (UScalar.cast .Usize (core.num.U64.count_ones w)).val = pop w := scalarOnes w

/-- The rank of the first ordinal of each word. -/
def offsets (at_ : Nat) : List Std.U64 → List Nat
  | [] => []
  | w :: ws => at_ :: offsets (at_ + pop w) ws

theorem offsets_get (ws : List Std.U64) (a k : Nat) (h : k < ws.length) : (offsets a ws)[k]? = some (a + pops (ws.take k)) := by
  induction ws generalizing a k with
  | nil => simp at h
  | cons w ws ih =>
    cases k with
    | zero => simp [offsets,pops]
    | succ k => simp [offsets,ih (a + pop w) k (by simpa using h),pops]; omega

theorem offsets_length (ws : List Std.U64) (a : Nat) : (offsets a ws).length = ws.length := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => simp [offsets,ih]

private theorem offsets_append (xs ys : List Std.U64) (a : Nat) : offsets a (xs ++ ys) = offsets a xs ++ offsets (a + pops xs) ys := by
  induction xs generalizing a with
  | nil => simp [offsets,pops]
  | cons x xs ih => simp [offsets,ih,pops,Nat.add_assoc]

private theorem unroll_words (it : core.slice.iter.Iter Std.U64) (v : alloc.vec.Vec Std.Usize) (a : Std.Usize) :
    ordinal_starts_loop0_loop0 it v a = (do
      let r ← ordinal_starts_loop0_loop0.body it v a
      match r with
      | cont x => ordinal_starts_loop0_loop0 x.1 x.2.1 x.2.2
      | done r => ok r) := by
  unfold ordinal_starts_loop0_loop0
  rw [loop.eq_def]
  refine congrArg (ordinal_starts_loop0_loop0.body it v a >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem block (s : Slice Std.U64) (k : Nat) (v : alloc.vec.Vec Std.Usize) (a : Std.Usize)
    (room : v.val.length + (s.val.drop k).length ≤ Usize.max) (fits : a.val + pops (s.val.drop k) ≤ Usize.max) :
    ∃ r, ordinal_starts_loop0_loop0 ⟨s,k⟩ v a = ok r ∧ r.val.map (·.val) = v.val.map (·.val) ++ offsets a.val (s.val.drop k) := by
  induction h : s.val.drop k generalizing k v a with
  | nil =>
    have := List.drop_eq_nil_iff.mp h
    refine ⟨v,?_,by simp [offsets]⟩
    rw [unroll_words]
    simp only [ordinal_starts_loop0_loop0.body,core.slice.iter.IteratorSliceIter.next,Slice.len_val,Slice.length,Nat.not_lt.mpr this,_root_.dite_false,
      uncurry,bind_ok,bind_tc_ok]
  | cons w ws ih =>
    have lt : k < s.val.length := by
      by_contra c; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
    have parts := h
    rw [List.drop_eq_getElem_cons lt] at parts
    obtain ⟨ew,ews⟩ := List.cons.inj parts
    rw [h] at room fits
    simp only [List.length_cons,pops,List.map_cons,List.sum_cons] at room fits
    obtain ⟨v',push,ev⟩ := Straight.result (alloc.vec.Vec.push_spec v a (by omega))
    obtain ⟨a',add,wrap,ea⟩ := Straight.plusSize a (UScalar.cast .Usize (core.num.U64.count_ones w)) (by rw [counted]; omega)
    rw [counted] at ea
    obtain ⟨r,run,e⟩ := ih (k + 1) v' a' (by rw [ews,ev]; simp; omega) (by rw [ews,ea]; unfold pops; omega) ews
    refine ⟨r,?_,by rw [e,ev,ea]; simp [offsets]⟩
    rw [unroll_words]
    have next : core.slice.iter.IteratorSliceIter.next (⟨s,k⟩ : core.slice.iter.Iter Std.U64) = ok (some w,⟨s,k + 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show k < s.len.val from lt)]
      exact congrArg (fun x => ok (some x,_)) ew
    simp only [ordinal_starts_loop0_loop0.body,next,push,lift,add,wrap,uncurry,bind_ok,bind_tc_ok]
    exact run

/-- The number of marks in each block of `n` words. -/
inductive Blocked (n : Nat) : List Std.U64 → List Std.Usize → Prop
  | nil : Blocked n [] []
  | cons {ws c cs} (some_ : ws ≠ []) (count : c.val = pops (ws.take n)) (rest : Blocked n (ws.drop n) cs) : Blocked n ws (c :: cs)

private theorem unroll_blocks (it : core.iter.adapters.zip.Zip (core.slice.iter.Chunks Std.U64) (core.slice.iter.Iter Std.Usize))
    (v : alloc.vec.Vec Std.Usize) (a : Std.Usize) :
    ordinal_starts_loop0 it v a = (do
      let r ← ordinal_starts_loop0.body it v a
      match r with
      | cont x => ordinal_starts_loop0 x.1 x.2.1 x.2.2
      | done r => ok r) := by
  unfold ordinal_starts_loop0
  rw [loop.eq_def]
  refine congrArg (ordinal_starts_loop0.body it v a >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem blocks (counts : Slice Std.Usize) (n : Std.Usize) (ws : List Std.U64) (cs : List Std.Usize)
    (blocked : Blocked n.val ws cs) : ∀ (it : core.slice.iter.Chunks Std.U64) (k : Nat) (v : alloc.vec.Vec Std.Usize) (a : Std.Usize),
      it.rest.val = ws → it.width = n → counts.val.drop k = cs → v.val.length + ws.length ≤ Usize.max → a.val + pops ws ≤ Usize.max →
      ∃ r t, ordinal_starts_loop0 ⟨it,⟨counts,k⟩⟩ v a = ok (r,t) ∧ r.val.map (·.val) = v.val.map (·.val) ++ offsets a.val ws ∧
        t.val = a.val + pops ws := by
  induction blocked with
  | nil =>
    intro it k v a er _ _ _ _
    refine ⟨v,a,?_,by simp [offsets],by simp [pops]⟩
    rw [unroll_blocks]
    simp only [ordinal_starts_loop0.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorChunks.next,er,List.isEmpty_nil,ite_true,uncurry,bind_ok,bind_tc_ok]
  | @cons ws c cs nonempty count _ ih =>
    intro it k v a er ew ec room fits
    have lt : k < counts.val.length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at ec; cases ec
    have parts := ec
    rw [List.drop_eq_getElem_cons lt] at parts
    obtain ⟨e1,e2⟩ := List.cons.inj parts
    have cut : pops ws = pops (ws.take n.val) + pops (ws.drop n.val) := by
      conv_lhs => rw [← List.take_append_drop n.val ws]
      simp only [pops,List.map_append,List.sum_append]
    have len : ws.length = (ws.take n.val).length + (ws.drop n.val).length := by
      rw [← List.length_append,List.take_append_drop]
    obtain ⟨hd,tl,step,eh,et⟩ : ∃ (hd tl : Slice Std.U64), core.slice.iter.IteratorChunks.next it = ok (some hd,{it with rest := tl}) ∧
        hd.val = ws.take n.val ∧ tl.val = ws.drop n.val := by
      unfold core.slice.iter.IteratorChunks.next
      rw [ite_eq_right (by simpa [er] using nonempty)]
      exact ⟨_,_,rfl,by rw [Slice.from_val,er,ew],by rw [Slice.from_val,er,ew]⟩
    have next : core.slice.iter.IteratorSliceIter.next (⟨counts,k⟩ : core.slice.iter.Iter Std.Usize) = ok (some c,⟨counts,k + 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show k < counts.len.val from lt)]
      exact congrArg (fun x => ok (some x,_)) e1
    obtain ⟨v',run,ev⟩ := block hd 0 v a (by rw [List.drop_zero,eh]; omega) (by rw [List.drop_zero,eh]; omega)
    rw [List.drop_zero,eh] at ev
    obtain ⟨a',add,wrap,ea⟩ := Straight.plusSize a c (by omega)
    have lv : v'.val.length = v.val.length + (ws.take n.val).length := by
      have := congrArg List.length ev
      simpa [offsets_length] using this
    obtain ⟨r,t,go,er',et'⟩ := ih {it with rest := tl} (k + 1) v' a' et ew e2 (by omega) (by omega)
    refine ⟨r,t,?_,?_,by omega⟩
    · rw [unroll_blocks]
      have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter hd = ok ⟨hd,0⟩ := rfl
      simp only [ordinal_starts_loop0.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,next,start,run,add,wrap,lift,
        uncurry,bind_ok,bind_tc_ok]
      exact go
    · rw [er',ev,ea,count,List.append_assoc,← offsets_append,List.take_append_drop]

/-- The start of each word is the number of marks before it, for any block size. -/
theorem starts_exact (n : Std.Usize) (words : Slice Std.U64) (counts : Slice Std.Usize) (positive : 0 < n.val)
    (blocked : Blocked n.val words.val counts.val) (fits : pops words.val ≤ Usize.max) :
    ∃ starts total, ordinal_starts n words counts = ok (starts,total) ∧ starts.val.map (·.val) = offsets 0 words.val ∧
      total.val = (held words.val).length := by
  have empty : (alloc.vec.Vec.with_capacity Std.Usize words.len).val = [] := rfl
  obtain ⟨r,t,run,er,et⟩ := blocks counts n words.val counts.val blocked ⟨words,n,positive⟩ 0
    (alloc.vec.Vec.with_capacity Std.Usize words.len) 0#usize rfl rfl rfl (by rw [empty]; simp) (by simpa using fits)
  refine ⟨r,t,?_,by simpa [empty] using er,by rw [held_count]; simpa using et⟩
  have a : core.slice.Slice.chunks words n = ok ⟨words,n,positive⟩ := by unfold core.slice.Slice.chunks; rw [dite_eq_left positive]
  unfold ordinal_starts
  have b : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorChunks Std.U64)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize) ⟨words,n,positive⟩ counts = ok ⟨⟨words,n,positive⟩,⟨counts,0⟩⟩ := by
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default
    exact Straight.pass rfl _
  simp only [a,b,bind_ok,bind_tc_ok]
  exact run

private theorem flagged (j : Std.Usize) (small : j.val < 64) : (1#u64 <<< j : Result Std.U64) = ok ⟨single j.val⟩ := by
  change UScalar.shiftLeft (1#u64) j.val = _
  simp only [UScalar.shiftLeft,show j.val < UScalarTy.U64.numBits from small,ite_true]
  rfl

private theorem both (a b : Word) (q : Nat) : (BitVec.and a b).getLsbD q = (a.getLsbD q && b.getLsbD q) := BitVec.getLsbD_and ..

private theorem narrow (j : Std.Usize) (small : j.val < 64) : (UScalar.cast .U32 j).val % 64 = j.val := by
  have : (UScalar.cast .U32 j).val = j.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact lt_of_lt_of_le small (by decide)
  rw [this,Nat.mod_eq_of_lt small]

private theorem flagged' (j : Std.Usize) (small : j.val < 64) : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 j) = ⟨single j.val⟩ :=
  congrArg (fun n => (⟨(1#64).shiftLeft n⟩ : Std.U64)) (narrow j small)

private theorem shifted' (w : Std.U64) (j : Std.Usize) (small : j.val < 64) : Std.U64.wrapping_shr w (UScalar.cast .U32 j) = ⟨w.bv >>> j.val⟩ :=
  congrArg (fun n => (⟨w.bv.ushiftRight n⟩ : Std.U64)) (narrow j small)

/-- The rank of an ordinal is the number of marks below it. -/
theorem rank_exact (words : Slice Std.U64) (starts : Slice Std.Usize) (o : Std.Usize) (inside_ : o.val < 64 * words.val.length)
    (begins : starts.val.map (·.val) = offsets 0 words.val) (fits : pops words.val ≤ Usize.max) :
    ∃ r, ordinal_rank words starts o = ok r ∧ r.val = prior words.val o.val := by
  have k : o.val / 64 < words.val.length := by omega
  have ls : starts.val.length = words.val.length := by
    have := congrArg List.length begins
    simpa [offsets_length] using this
  obtain ⟨i,div,ei⟩ := UScalar.div_spec o (y := 64#usize) (by decide)
  obtain ⟨j,mod,ej⟩ := Straight.result (UScalar.rem_spec o (y := 64#usize) (by decide))
  have ei : i.val = o.val / 64 := ei
  have ej : j.val = o.val % 64 := ej
  have small : j.val < 64 := by omega
  have flag := flagged j small
  have flag' := flagged' j small
  have fv : (⟨single j.val⟩ : Std.U64).val = 2 ^ j.val := by
    change (1#64 <<< j.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simp
    exact Nat.pow_lt_pow_right (by decide) small
  obtain ⟨low,sub,wrapLow,el⟩ := Straight.minus64 ⟨single j.val⟩ 1#u64 (by rw [fv]; exact Nat.two_pow_pos _)
  obtain ⟨w,readW,ew⟩ := Straight.result (Slice.index_usize_spec words i (by rw [Slice.length]; omega))
  obtain ⟨s,readS,es⟩ := Straight.result (Slice.index_usize_spec starts i (by rw [Slice.length]; omega))
  have below : pop (w &&& low) = ((List.range j.val).filter w.bv.getLsbD).length := by
    refine congrArg List.length ((increasing _).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun q => ?_)
    rw [mem,List.mem_filter,List.mem_range]
    have lowBit : low.bv.getLsbD q = decide (q < j.val) := by
      rw [BitVec.getLsbD]
      change low.val.testBit q = _
      rw [el,fv]
      exact Nat.testBit_two_pow_sub_one ..
    change q < 64 ∧ (BitVec.and w.bv low.bv).getLsbD q = true ↔ _
    rw [both,lowBit]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨by omega,h.2,h.1⟩⟩
  have base : s.val = prior words.val (64 * i.val) := by
    rw [words_below _ _ (by omega)]
    have := offsets_get words.val 0 i.val (by omega)
    rw [← begins] at this
    simp [show i.val < starts.val.length by omega] at this
    rw [es]; simpa using this
  have split : o.val = 64 * i.val + j.val := by omega
  have total : s.val + pop (w &&& low) = prior words.val o.val := by
    rw [below,base,split,inside words.val i.val j.val (by omega) (by omega),ew]
  obtain ⟨r,add,wrap,er⟩ := Straight.plusSize s (UScalar.cast .Usize (core.num.U64.count_ones (w &&& low)))
    (by rw [counted,total]; exact (prior_le _ (by omega)).trans fits)
  refine ⟨r,?_,by rw [er,counted,total]⟩
  unfold ordinal_rank
  simp only [div,mod,flag,flag',sub,wrapLow,readW,readS,lift,add,wrap,bind_ok,bind_tc_ok]

/-- The word and bit of an ordinal. -/
theorem mark_exact (o : Std.Usize) : ∃ w b, ordinal_mark o = ok (w,b) ∧ w.val = o.val / 64 ∧ b.bv = single (o.val % 64) := by
  obtain ⟨i,div,ei⟩ := UScalar.div_spec o (y := 64#usize) (by decide)
  obtain ⟨j,mod,ej⟩ := Straight.result (UScalar.rem_spec o (y := 64#usize) (by decide))
  have ej : j.val = o.val % 64 := ej
  refine ⟨i,⟨single j.val⟩,?_,ei,by rw [← ej]⟩
  unfold ordinal_mark
  simp only [div,mod,lift,flagged' j (by omega),flagged j (by omega),bind_ok,bind_tc_ok]

/-- Set the bit of an ordinal, as each worker does with an atomic OR. -/
def paint (ws : List Std.U64) (o : Std.Usize) : List Std.U64 :=
  match (ordinal_mark o).match with
  | .ok (w,b) => ws.modify w.val (· ||| b)
  | _ => ws

private theorem paint_length (ws : List Std.U64) (o : Std.Usize) : (paint ws o).length = ws.length := by
  obtain ⟨w,b,run,_,_⟩ := mark_exact o
  simp [paint,run]

private theorem paint_on (ws : List Std.U64) (o : Std.Usize) (small : o.val < 64 * ws.length) (i : Nat) :
    on (paint ws o) i = true ↔ on ws i = true ∨ i = o.val := by
  obtain ⟨w,b,run,ew,eb⟩ := mark_exact o
  have e : paint ws o = ws.modify w.val (· ||| b) := by simp [paint,run]
  rw [e]
  unfold on
  rw [List.getElem?_modify]
  by_cases h : w.val = i / 64
  · have lt : i / 64 < ws.length := by omega
    simp only [h,ite_true,List.getElem?_eq_getElem lt,Option.map_some,Option.elim_some]
    change (ws[i / 64].bv ||| b.bv).getLsbD (i % 64) = true ↔ _
    rw [eb,mark _ _ _ (Nat.mod_lt _ (by decide))]
    refine or_congr Iff.rfl ?_
    omega
  · simp only [h,ite_false]
    have : i ≠ o.val := by omega
    simp [this]

/-- The bitmap depends only on which ordinals occur, so the workers may mark them in any order. -/
theorem painted (n : Nat) (os : List Std.Usize) (small : ∀ o ∈ os, o.val < 64 * n) :
    (os.foldl paint (List.replicate n 0#u64)).length = n ∧
      ∀ i, on (os.foldl paint (List.replicate n 0#u64)) i = true ↔ i ∈ os.map (·.val) := by
  suffices h : ∀ ws : List Std.U64, ws.length = n → (os.foldl paint ws).length = n ∧
      ∀ i, on (os.foldl paint ws) i = true ↔ on ws i = true ∨ i ∈ os.map (·.val) by
    obtain ⟨a,b⟩ := h (List.replicate n 0#u64) (by simp)
    refine ⟨a,fun i => (b i).trans (or_iff_right ?_)⟩
    unfold on
    rw [List.getElem?_replicate]
    split <;> simp
  induction os with
  | nil => intro ws e; simpa using e
  | cons o os ih =>
    intro ws e
    obtain ⟨a,b⟩ := ih (fun x hx => small x (by simp [hx])) (paint ws o) (by rw [paint_length,e])
    refine ⟨a,fun i => ?_⟩
    rw [List.foldl_cons,b,paint_on ws o (by rw [e]; exact small o (by simp))]
    simp [or_assoc]

/-- The marked ordinals are the given ones, each once. -/
theorem held_dedup (n : Nat) (os : List Std.Usize) (small : ∀ o ∈ os, o.val < 64 * n) :
    (held (os.foldl paint (List.replicate n 0#u64))).Perm (os.map (·.val)).dedup := by
  obtain ⟨len,marks⟩ := painted n os small
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_dedup _)).mpr fun i => ?_
  rw [List.mem_dedup,List.mem_filter,List.mem_range,marks,len]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
  exact small o mem

/-- The check accepts exactly the ordinals that are distinct and below the total. -/
theorem validate_exact (n : Nat) (os : List Std.Usize) (small : ∀ o ∈ os, o.val < 64 * n) (words : Slice Std.U64)
    (count items total : Std.Usize) (built : words.val = os.foldl paint (List.replicate n 0#u64)) (len : n = (total.val + 63) / 64)
    (counts : count.val = (held words.val).length) (all : items.val = os.length) :
    ∃ r, validate_ordinals words count items total = ok r ∧
      (r = .Ok () ↔ (os.map (·.val)).Nodup ∧ ∀ o ∈ os, o.val < total.val) := by
  have perm := held_dedup n os small
  obtain ⟨wl,marks⟩ := painted n os small
  rw [← built] at perm marks wl
  have same : count = items ↔ (os.map (·.val)).Nodup := by
    rw [UScalar.eq_equiv,counts,all,perm.length_eq]
    constructor
    · intro h
      rw [← List.dedup_eq_self]
      exact (List.dedup_sublist _).eq_of_length (by simpa using h)
    · intro h; rw [h.dedup]; simp
  unfold validate_ordinals
  by_cases c : count = items
  · have distinct := same.mp c
    simp only [c,bne_self_eq_false,Bool.false_eq_true,ite_false]
    by_cases m : total.val % 64 = 0
    · refine ⟨.Ok (),by simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,m],?_⟩
      simp only [distinct,true_and,true_iff]
      intro o h
      have := small o h
      omega
    · obtain ⟨last,sub,wrap,el⟩ := Straight.minusSize words.len 1#usize (by rw [Slice.len_val,Slice.length,wl]; scalar_tac)
      have el : last.val = n - 1 := by rw [el,Slice.len_val,Slice.length,wl]; rfl
      obtain ⟨w,read,ew⟩ := Straight.result (Slice.index_usize_spec words last (by rw [Slice.length]; omega))
      obtain ⟨j,mod,ej⟩ := Straight.result (UScalar.rem_spec total (y := 64#usize) (by decide))
      have ej : j.val = total.val % 64 := ej
      have shift : (w >>> j : Result Std.U64) = ok ⟨w.bv >>> j.val⟩ := by
        change UScalar.shiftRight w j.val = _
        simp only [UScalar.shiftRight,show j.val < UScalarTy.U64.numBits from (show j.val < 64 by omega),ite_true]
        rfl
      have shift' := shifted' w j (by omega)
      have beyond : (⟨w.bv >>> j.val⟩ : Std.U64) = 0#u64 ↔ ∀ o ∈ os, o.val < total.val := by
        have bitAt : ∀ q, q < 64 → (w.bv.getLsbD q = true ↔ 64 * (n - 1) + q ∈ os.map (·.val)) := by
          intro q hq
          rw [← marks]
          unfold on
          rw [show (64 * (n - 1) + q) / 64 = last.val by omega,show (64 * (n - 1) + q) % 64 = q by omega,
            List.getElem?_eq_getElem (by omega),Option.elim_some,ew]
        constructor
        · intro z o mem
          by_contra far
          have := small o mem
          have hit := (bitAt (o.val - 64 * (n - 1)) (by omega)).mpr (List.mem_map.mpr ⟨o,mem,by omega⟩)
          have clear := congrArg (fun x : Std.U64 => x.bv.getLsbD (o.val - total.val)) z
          have clear : (w.bv >>> j.val).getLsbD (o.val - total.val) = (0#64).getLsbD (o.val - total.val) := clear
          rw [BitVec.getLsbD_ushiftRight,show j.val + (o.val - total.val) = o.val - 64 * (n - 1) by omega,hit] at clear
          simp at clear
        · intro fine
          refine (UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_getLsbD_eq fun q hq => ?_)
          rw [BitVec.getLsbD_ushiftRight]
          refine (Bool.eq_false_iff.mpr fun hit => ?_).trans (by simp)
          have lt : j.val + q < 64 := by
            by_contra far
            rw [BitVec.getLsbD_of_ge _ _ (show 64 ≤ j.val + q by omega)] at hit
            cases hit
          obtain ⟨o,mem,e⟩ := List.mem_map.mp ((bitAt _ lt).mp hit)
          have := fine o mem
          omega
      by_cases z : (⟨w.bv >>> j.val⟩ : Std.U64) = 0#u64
      · refine ⟨.Ok (),?_,by simpa [distinct] using beyond.mp z⟩
        simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,m,sub,wrap,lift,read,mod,shift,shift',z]
      · refine ⟨.Err (toStr "ordinal outside range"),?_,?_⟩
        · have z' : ((⟨w.bv >>> j.val⟩ : Std.U64) != 0#u64) = true := by rw [bne_iff_ne]; exact z
          simp only [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,show (total.val % (64#usize).val == 0) = false from beq_false_of_ne m,sub,wrap,lift,read,
            mod,shift,shift',z',ite_true,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
        · simp only [reduceCtorEq,false_iff]; exact fun h => z (beyond.mpr h.2)
  · refine ⟨.Err (toStr "duplicate ordinal"),by simp [c],?_⟩
    simp only [reduceCtorEq,false_iff]; exact fun h => c (same.mpr h.1)

/-- Distinct ordinals have distinct ranks, and the ranks fill the output without a gap. -/
theorem every_slot_once (n : Nat) (os : List Std.Usize) (small : ∀ o ∈ os, o.val < 64 * n) (distinct : (os.map (·.val)).Nodup) :
    (os.map fun o => prior (os.foldl paint (List.replicate n 0#u64)) o.val).Perm (List.range os.length) := by
  generalize built : os.foldl paint (List.replicate n 0#u64) = ws
  have perm := held_dedup n os small
  rw [built,distinct.dedup] at perm
  have ranks : (held ws).map (prior ws) = List.range (held ws).length := by
    refine List.ext_getElem (by simp) fun k h _ => ?_
    simp only [List.length_map] at h
    rw [List.getElem_map,List.getElem_range]
    have at_ := held_rank ws (List.getElem_mem h)
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
    exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).mp e
  have := (perm.map (prior ws)).symm
  rw [ranks,perm.length_eq,List.length_map,List.map_map] at this
  exact this

#print axioms held_rank
#print axioms starts_exact
#print axioms rank_exact
#print axioms mark_exact
#print axioms painted
#print axioms held_dedup
#print axioms validate_exact
#print axioms every_slot_once
end OrdinalRanks
