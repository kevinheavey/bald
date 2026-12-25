import SortScatter

/-! `distribute`: the items in ranges of positions, each sorted by itself. -/
open Aeneas Aeneas.Std Result bald_bucket_sort bald_par
namespace SortParallel
variable {T F : Type}

/-- What `sort_by_position` asks of the order and of the position: a strict weak order, which the position never contradicts. -/
structure Keys (ord : core.cmp.Ord T) (fn : core.ops.function.Fn F T Std.U64) (f : F) (below_ : T → T → Bool) (key : T → Std.U64) : Prop where
  lt : core.slice.Slice.SortOrder ord below_
  cmp : ∀ xs, sort.Order ord.cmp xs below_
  part : ∀ a b, ∃ o, ord.partialOrdInst.partial_cmp a b = ok (some o) ∧ (o = .gt ↔ below_ b a = true)
  reads : ∀ x, fn.call f x = ok (key x)
  mono : ∀ a b, below_ a b = true → (key a).val ≤ (key b).val

/-- The same items in order. -/
def Sorted (below_ : T → T → Bool) (items v : List T) : Prop := v.Perm items ∧ v.Pairwise fun a b => below_ b a = false

/-! ### Splitters -/

set_option linter.unusedSimpArgs false in
theorem sample_ok {fn : core.ops.function.Fn F T Std.U64} {f : F} {key : T → Std.U64} (reads : ∀ x, fn.call f x = ok (key x))
    (items : Slice T) (buckets last : Std.Usize) (lv : last.val = buckets.val * 8) (some_ : 0 < items.val.length)
    (room : last.val * items.val.length ≤ Std.Usize.max) : ∀ (left : Nat) (a : Std.Usize) (sample : alloc.vec.Vec Std.U64),
      a.val + left = last.val → sample.val.length = a.val →
      ∃ out, splitters_loop0 fn ⟨a,last⟩ items buckets f sample = ok out ∧ out.val.length = last.val := by
  have small : last.val ≤ Std.Usize.max := by scalar_tac
  intro left
  induction left with
  | zero =>
    intro a sample now len
    refine ⟨sample,LoopRounds.last ?_,by omega⟩
    simp only [splitters_loop0.body,LoopRounds.noNumber a last (by omega),bind_ok,uncurry]
  | succ left ih =>
    intro a sample now len
    obtain ⟨n,nv,next⟩ := LoopRounds.number a last (by omega)
    obtain ⟨i1,t1,t2,v1⟩ := Straight.timesSize a items.len (by
      have := Nat.mul_le_mul_right items.val.length (show a.val ≤ last.val by omega)
      simp; omega)
    obtain ⟨i2,u1,u2,v2⟩ := Straight.timesSize buckets 8#usize (by scalar_tac)
    obtain ⟨i3,d1,v3⟩ := Straight.result (Std.Usize.div_spec i1 (y := i2) (by scalar_tac))
    have inside : i3.val < items.val.length := by
      rw [v3,Nat.div_lt_iff_lt_mul (by scalar_tac),v1,v2,Nat.mul_comm]
      simp only [Slice.len_val]
      refine Nat.mul_lt_mul_of_pos_left ?_ some_
      scalar_tac
    obtain ⟨t,look,_⟩ := Straight.result (Slice.index_usize_spec items i3 inside)
    obtain ⟨more,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec sample (key t) (by scalar_tac))
    obtain ⟨out,run,ol⟩ := ih n more (by omega) (by rw [pv]; simp; omega)
    refine ⟨out,(LoopRounds.more ?_).trans run,ol⟩
    simp only [splitters_loop0.body,next,bind_ok,uncurry,t1,t2,u1,u2,lift,d1,look,reads,push]

set_option linter.unusedSimpArgs false in
theorem picked (sample : alloc.vec.Vec Std.U64) (buckets : Std.Usize) (len : sample.val.length = buckets.val * 8) :
    ∀ (left : Nat) (a : Std.Usize) (out : alloc.vec.Vec Std.U64), 0 < a.val → a.val + left = buckets.val →
      out.val = (List.range (a.val - 1)).map (fun i => sample.val.getD ((i+1)*8) 0#u64) →
      ∃ all, splitters_loop1 ⟨a,buckets⟩ sample out = ok all ∧
        all.val = (List.range (buckets.val - 1)).map (fun i => sample.val.getD ((i+1)*8) 0#u64) := by
  have small := sample.property
  have small' : sample.val.length ≤ Std.Usize.max := small
  intro left
  induction left with
  | zero =>
    intro a out pos now val
    obtain rfl : a = buckets := UScalar.eq_of_val_eq (by omega)
    refine ⟨out,LoopRounds.last ?_,val⟩
    simp only [splitters_loop1.body,LoopRounds.noNumber a a (by omega),bind_ok,uncurry]
  | succ left ih =>
    intro a out pos now val
    obtain ⟨n,nv,next⟩ := LoopRounds.number a buckets (by omega)
    obtain ⟨i,t1,t2,v1⟩ := Straight.timesSize a 8#usize (by scalar_tac)
    have inside : i.val < sample.val.length := by rw [v1,len]; scalar_tac
    obtain ⟨x,look,xv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec sample i inside)
    obtain ⟨more,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec out x (by
      have : out.val.length = a.val - 1 := by rw [val]; simp
      scalar_tac))
    obtain ⟨all,run,av⟩ := ih n more (by omega) (by omega) (by
      rw [pv,val,nv,show a.val + 1 - 1 = (a.val - 1) + 1 by omega,List.range_succ,List.map_append]
      congr 1
      simp only [List.map_cons,List.map_nil,show a.val - 1 + 1 = a.val by omega]
      rw [xv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [v1] at inside; exact inside)]
      simp only [v1,Option.getD_some]
      rfl)
    refine ⟨all,(LoopRounds.more ?_).trans run,av⟩
    simp only [splitters_loop1.body,next,bind_ok,uncurry,t1,t2,lift,alloc.vec.Vec.index_slice_index,look,push]

set_option linter.unusedSimpArgs false in
/-- The splitters ascend, one fewer than there are buckets. -/
theorem splitters_ok {fn : core.ops.function.Fn F T Std.U64} {f : F} {key : T → Std.U64} (reads : ∀ x, fn.call f x = ok (key x))
    (items : Slice T) (buckets : Std.Usize) (pos : 0 < buckets.val) (some_ : 0 < items.val.length)
    (room : buckets.val * 8 * items.val.length ≤ Std.Usize.max) :
    ∃ v, splitters fn items buckets f = ok v ∧ v.val.length = buckets.val - 1 ∧ v.val.Pairwise fun a b => a.val ≤ b.val := by
  obtain ⟨last,t1,t2,lv⟩ := Straight.timesSize buckets 8#usize (Nat.le_trans (Nat.le_mul_of_pos_right _ some_) room)
  have lv' : last.val = buckets.val * 8 := lv
  obtain ⟨sample,made,sl⟩ := sample_ok reads items buckets last lv' some_ (by rw [lv']; exact room) last.val 0#usize
    (alloc.vec.Vec.with_capacity Std.U64 last) (by simp) rfl
  obtain ⟨s,sorts,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_u64.spec sample.slice)
  obtain ⟨one,m1,m2,_⟩ := Straight.minusSize buckets 1#usize pos
  have len : (⟨s⟩ : alloc.vec.Vec Std.U64).val.length = buckets.val * 8 := by
    rw [← lv',← sl]; exact perm.length_eq
  obtain ⟨v,run,vv⟩ := picked ⟨s⟩ buckets len (buckets.val - 1) 1#usize (alloc.vec.Vec.with_capacity Std.U64 one) Nat.one_pos
    (by scalar_tac) rfl
  refine ⟨v,?_,by rw [vv]; simp,?_⟩
  · simp only [splitters,t1,t2,lift,bind_ok]
    refine (Straight.pass made _).trans ?_
    simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry,sorts,m1,m2]
    exact run
  · rw [vv,List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt => ?_
    have a : (i+1)*8 < s.val.length := by have := List.mem_range.mp hi; have : s.val.length = buckets.val * 8 := len; omega
    have b : (j+1)*8 < s.val.length := by have := List.mem_range.mp hj; have : s.val.length = buckets.val * 8 := len; omega
    have := List.pairwise_iff_getElem.mp order _ _ a b (by omega)
    simpa [alloc.vec.Vec.val,List.getD_eq_getElem?_getD,a,b] using this

/-- In a list that ascends, the numbers up to `a` are the first ones. -/
theorem count_first (a : Nat) : ∀ (l : List Std.U64), l.Pairwise (fun x y => x.val ≤ y.val) → ∀ i (h : i < l.length),
    decide (l[i].val ≤ a) = decide (i < l.countP fun x => x.val ≤ a) := by
  intro l
  induction l with
  | nil => intro _ i h; simp at h
  | cons x xs ih =>
    intro order i h
    rw [List.pairwise_cons] at order
    by_cases le : x.val ≤ a
    · rw [List.countP_cons_of_pos (by simpa using le)]
      cases i with
      | zero => simp [le]
      | succ i => simpa using ih order.2 i (by simpa using h)
    · have none : xs.countP (fun x => x.val ≤ a) = 0 := by
        rw [List.countP_eq_zero]; intro y m; have := order.1 y m; simp; omega
      rw [List.countP_cons_of_neg (by simpa using le),none]
      cases i with
      | zero => simp [le]
      | succ i =>
        have := order.1 _ (List.getElem_mem (show i < xs.length by simpa using h))
        simp; omega

theorem bucket_ok (s : Slice Std.U64) (order : s.val.Pairwise fun a b => a.val ≤ b.val) (at_ : Std.U64) :
    ∃ k, bucket_of s at_ = ok k ∧ k.val = s.val.countP fun x => x.val ≤ at_.val := by
  have ask : ∀ i (h : i < s.val.length), bucket_of.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool.call_mut at_ s.val[i] =
      ok (decide (i < s.val.countP fun x => x.val ≤ at_.val),at_) := by
    intro i h
    rw [← count_first at_.val s.val order i h]
    simp only [bucket_of.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool.call_mut,UScalar.le_equiv]
  obtain ⟨k,run,kv⟩ := Straight.result (core.slice.Slice.partition_point.spec bucket_of.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool s at_
    _ List.countP_le_length ask)
  exact ⟨k,run,kv⟩

/-! ### Ranges -/

theorem lens_flatten {xs ys : List (Slice T)} (h : xs.map (·.val.length) = ys.map (·.val.length)) :
    (xs.map (·.val)).flatten.length = (ys.map (·.val)).flatten.length := by
  rw [List.length_flatten,List.length_flatten,List.map_map,List.map_map]; exact congrArg List.sum h

set_option linter.unusedSimpArgs false in
/-- The loop cuts `rest` into the lists `bs`. Whatever has the same lengths goes back in its place. -/
theorem ranges_run (starts_ : Slice Std.Usize) (last : Std.Usize) : ∀ (bs : List (List T)) (a : Std.Usize) (rest : Slice T)
    (made : alloc.vec.Vec (Slice T)) (back : Slice T → alloc.vec.Vec (Slice T) → Slice T × alloc.vec.Vec (Slice T)),
    a.val + bs.length = last.val → last.val < starts_.val.length → rest.val = bs.flatten → made.val.length = a.val →
    (∀ i (h : i < bs.length), (nats starts_.val).getD (a.val+i+1) 0 = (nats starts_.val).getD (a.val+i) 0 + bs[i].length) →
    (∀ (s : Slice T) (w : alloc.vec.Vec (Slice T)), s.val.length = rest.val.length → w.val.map (·.val.length) = made.val.map (·.val.length) →
      (back s w).1.val = (w.val.map (·.val)).flatten ++ s.val) →
    ∃ out fin, ranges_loop ⟨a,last⟩ back starts_ made rest = ok (out,fin) ∧ out.val.map (·.val) = made.val.map (·.val) ++ bs ∧
      ∀ w : alloc.vec.Vec (Slice T), w.val.map (·.val.length) = out.val.map (·.val.length) → (fin w).val = (w.val.map (·.val)).flatten := by
  intro bs
  induction bs with
  | nil =>
    intro a rest made back now inside whole len cuts returns
    have none_ : rest.val = [] := by simpa using whole
    refine ⟨made,fun v => (back rest v).1,LoopRounds.last ?_,by simp,fun w same => ?_⟩
    · simp only [ranges_loop.body,LoopRounds.noNumber a last (by simp at now; omega),bind_ok,uncurry]
    · have := returns rest w rfl same
      rw [none_,List.append_nil] at this
      exact this
  | cons b bs ih =>
    intro a rest made back now inside whole len cuts returns
    simp only [List.length_cons] at now
    have bounded : starts_.val.length ≤ Std.Usize.max := starts_.property
    obtain ⟨n,nv,next⟩ := LoopRounds.number a last (by omega)
    obtain ⟨n',p1,p2,pv⟩ := Straight.plusSize a 1#usize (by scalar_tac)
    obtain rfl : n = n' := UScalar.eq_of_val_eq (by rw [pv,nv]; rfl)
    obtain ⟨hi,look1,hv⟩ := Straight.result (Slice.index_usize_spec starts_ n (by simp; omega))
    obtain ⟨lo,look2,lv⟩ := Straight.result (Slice.index_usize_spec starts_ a (by simp; omega))
    have cut := cuts 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at cut
    have read (i : Nat) (h : i < starts_.val.length) : (nats starts_.val).getD i 0 = (starts_.val[i]).val := by
      simp [nats,List.getD_eq_getElem?_getD,h]
    rw [read _ (by omega),read _ (by omega)] at cut
    have cut' : hi.val = lo.val + b.length := by rw [hv,lv]; simp only [nv]; exact cut
    obtain ⟨size,m1,m2,sv⟩ := Straight.minusSize hi lo (by omega)
    have fits : size.val ≤ rest.val.length := by rw [whole]; simp; omega
    obtain ⟨⟨⟨range,tail⟩,put⟩,split_,rl,tl,rv,tv,joins⟩ := Straight.result (core.slice.Slice.split_at_mut.spec rest size fits)
    simp only at rl tl rv tv joins
    have rv' : range.val = b := by rw [rv,whole,show size.val = b.length by omega]; simp
    have tv' : tail.val = bs.flatten := by rw [tv,whole,show size.val = b.length by omega]; simp
    obtain ⟨more,push,mv⟩ := Straight.result (alloc.vec.Vec.push_spec made range (show made.val.length < _ by omega))
    obtain ⟨out,fin,run,ov,fv⟩ := ih n tail more (fun s v =>
        let (v1,s1) := (v.shorter v.val.dropLast (by simp),v.val.getLast?.getD range)
        let s2 := put (s1,s)
        back s2 v1) (by omega) inside tv' (by rw [mv]; simp; omega) (by
      intro i h
      have := cuts (i+1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [nv,show a.val+1+i+1 = a.val+(i+1)+1 by omega,show a.val+1+i = a.val+(i+1) by omega]
      exact this) (by
      intro s w sl wl
      rw [mv,List.map_append] at wl
      have ne : w.val ≠ [] := by rintro e; rw [e] at wl; simp at wl
      obtain ⟨init,x,wv⟩ : ∃ init x, w.val = init ++ [x] := ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
      rw [wv,List.map_append] at wl
      have parts := List.append_inj' wl (by simp)
      have xl : x.val.length = range.val.length := by simpa using parts.2
      have got := joins x s (xl.trans rl) (sl.trans tl)
      have before := returns (put (x,s)) (w.shorter w.val.dropLast (by simp)) (by simpa using got.2) (by
        simp only [alloc.vec.Vec.shorter]
        simpa [wv] using parts.1)
      simp only [wv,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some]
      simp only [wv] at before
      refine before.trans ?_
      rw [got.1]
      simp [alloc.vec.Vec.shorter,wv])
    refine ⟨out,fin,(LoopRounds.more ?_).trans run,by rw [ov,mv]; simp [rv'],fv⟩
    simp only [ranges_loop.body,next,bind_ok,uncurry,p1,p2,m1,m2,lift,look1,look2,split_,alloc.vec.Vec.push_borrowed,push]

/-! ### Everything together -/

/-- The three ways to sort a range agree: a sorted permutation. -/
theorem range_sorted {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {below_ : T → T → Bool} {key : T → Std.U64}
    (keys : Keys ord fn f below_ key) (par : Par) (s : Slice T) :
    (∃ out, core.slice.Slice.sort_unstable ord s = ok out ∧ Sorted below_ s.val out.val) ∧
    ∃ out, bald_par.Par.sort_unstable ord par s = ok out ∧ Sorted below_ s.val out.val :=
  ⟨Straight.result (core.slice.Slice.sort_unstable.spec ord s below_ keys.lt),ParLaws.unstable_ok (keys.cmp s.val)⟩

theorem below_all (gs : List Nat) (b : Nat) (all : ∀ x ∈ gs, x < b) : below gs b = gs.length := by
  rw [below,List.countP_eq_length]; simpa using all

/-- The slots of a stable sort by bucket, cut at the starts, are the buckets. -/
theorem ranges_ok {g : T → Nat} {items v : List T} (placed : SortedLists.Placed g items v) (buckets : Std.Usize) (all : ∀ x ∈ items, g x < buckets.val)
    (s : Slice T) (sv : s.val = v) (starts_ : Slice Std.Usize)
    (cuts : nats starts_.val = (List.range (buckets.val+1)).map (below (items.map g))) :
    ∃ out fin, ranges s starts_ buckets = ok (out,fin) ∧ out.val.map (·.val) = (List.range buckets.val).map (SortedLists.bucket g v) ∧
      ∀ w : alloc.vec.Vec (Slice T), w.val.map (·.val.length) = out.val.map (·.val.length) → (fin w).val = (w.val.map (·.val)).flatten := by
  have len : starts_.val.length = buckets.val + 1 := by simpa [nats] using congrArg List.length cuts
  have get (i : Nat) (h : i < buckets.val + 1) : (nats starts_.val).getD i 0 = below (v.map g) i := by
    rw [cuts,SortedLists.below_perm placed.perm]; simp [List.getD_eq_getElem?_getD,h]
  obtain ⟨out,fin,run,ov,fv⟩ := ranges_run starts_ buckets ((List.range buckets.val).map (SortedLists.bucket g v)) 0#usize s
    (alloc.vec.Vec.with_capacity (Slice T) buckets) (fun s v => (s,v)) (by simp) (by omega)
    (by rw [SortedLists.buckets_join buckets.val v placed.ordered fun x m => all x (placed.perm.mem_iff.mp m)]; exact sv) rfl (by
      intro i h
      have h' : i < buckets.val := by simpa using h
      simp only [show (0#usize).val = 0 from rfl,Nat.zero_add,List.getElem_map,List.getElem_range]
      rw [get _ (by omega),get _ (by omega),SortedLists.bucket_length]) (by
      intro s w _ wl
      have : w.val = [] := by
        have := congrArg List.length wl
        simpa [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new] using this
      simp [this])
  exact ⟨out,fin,run,by rw [ov]; simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],fv⟩

/-- How many splitters are at or below the key of an item. -/
def level (splitters_ : List Std.U64) (key : T → Std.U64) (x : T) : Nat := splitters_.countP fun s => s.val ≤ (key x).val

theorem level_mono {splitters_ : List Std.U64} {key : T → Std.U64} {a b : T} (h : (key a).val ≤ (key b).val) :
    level splitters_ key a ≤ level splitters_ key b :=
  List.countP_mono_left fun s _ => by simp only [decide_eq_true_iff]; omega

/-- Once the items are at their slots, sorting each range sorts all of them. -/
theorem sorted_ranges {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {below_ : T → T → Bool} {key : T → Std.U64}
    (keys : Keys ord fn f below_ key) (copy : core.marker.Copy T) (par : Par) {splitters_ : List Std.U64} {items v : List T}
    (buckets : Std.Usize) (count : splitters_.length < buckets.val) {g : T → Nat} (gv : g = level splitters_ key) (placed : SortedLists.Placed g items v)
    (out : alloc.vec.Vec (Slice T)) (ov : out.val.map (·.val) = (List.range buckets.val).map (SortedLists.bucket g v)) (large : Std.Usize) :
    ∃ r, bald_par.ParIteratorExt.for_each_par.default (lends := lends_items (Slice T))
        (bald_par.ParIteratorExt.Blanket (rayon.vec.IntoIter.Insts.RayonIterParallelIterator (Slice T)))
        (distribute.closure_2.Insts.CoreOpsFunctionFnPairShared7ParMut4SliceTuple copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord))
        ⟨par,out⟩ (large,()) = ok r ∧
      r.vec.val.map (·.val.length) = out.val.map (·.val.length) ∧ Sorted below_ items (r.vec.val.map (·.val)).flatten := by
  subst gv
  obtain ⟨r,run,rl,each_⟩ := ParLaws.for_each_par_ok (lends := lends_items (Slice T)) (inst := rayon.vec.IntoIter.Insts.RayonIterParallelIterator (Slice T))
    (fn := distribute.closure_2.Insts.CoreOpsFunctionFnPairShared7ParMut4SliceTuple copy fn (Ascending.Insts.Bald_bucket_sortSortRange ord))
    (i := ⟨par,out⟩) (large,()) (ParLaws.gives_vec par out) (post := fun _ (x y : Slice T) => Sorted below_ x.val y.val)
    (after := fun r => r.vec.val.length = out.val.length ∧ ∀ (n : Nat) (x : Slice T), out.val[n]? = some x → ∃ y : Slice T, r.vec.val[n]? = some y ∧ Sorted below_ x.val y.val)
    (by
      intro par n x _
      obtain ⟨⟨a,ra,ha⟩,b,rb,hb⟩ := range_sorted keys par x
      change ∃ y, distribute.closure_2.Insts.CoreOpsFunctionFnPairShared7ParMut4SliceTuple.call copy fn _ (large,()) (par,x) = ok y ∧ _
      change ∃ y, (if x.len > large then bald_par.Par.sort_unstable ord par x else core.slice.Slice.sort_unstable ord x) = ok y ∧ _
      rw [ra,rb]
      split
      · exact ⟨b,rfl,hb⟩
      · exact ⟨a,rfl,ha⟩)
    (by
      intro all len good
      simp only [Lends.put]
      rw [dite_eq_left len]
      exact ⟨_,rfl,by simpa using len,by simpa using good⟩)
  have rows : out.val.length = buckets.val := by simpa using congrArg List.length ov
  have at_ : ∀ b (h : b < buckets.val), Sorted below_ (SortedLists.bucket (level splitters_ key) v b) (r.vec.val[b]'(by omega)).val := by
    intro b h
    obtain ⟨y,get,good⟩ := each_ b _ (List.getElem?_eq_getElem (show b < out.val.length by omega))
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at get
    have here : (out.val[b]'(by omega)).val = SortedLists.bucket (level splitters_ key) v b := by
      have := congrArg (fun l : List (List T) => l[b]?) ov
      simpa [h,rows] using this
    rw [get,← here]; exact good
  have listed : r.vec.val.map (·.val) = (List.range buckets.val).map fun b => ((r.vec.val[b]?.map (·.val)).getD []) :=
    List.ext_getElem (by simp; omega) fun b h _ => by
      have : b < r.vec.val.length := by simpa using h
      simp [this]
  have sorted := SortedLists.join_sorted (g := level splitters_ key) (after := fun a b => below_ b a = true) (v := v)
    (fun a b lt bad => absurd (level_mono (splitters_ := splitters_) (keys.mono b a bad)) (by omega)) buckets.val
    (fun b => (r.vec.val[b]?.map (·.val)).getD []) (fun b h => by
      have := at_ b h
      simp only [List.getElem?_eq_getElem (show b < r.vec.val.length by omega),Option.map_some,Option.getD_some]
      exact ⟨this.1,this.2.imp fun h => by simp [h]⟩)
    placed.ordered fun x _ => Nat.lt_of_le_of_lt List.countP_le_length count
  rw [← listed] at sorted
  refine ⟨r,run,?_,sorted.1.trans placed.perm,sorted.2.imp fun h => by simpa using h⟩
  refine List.ext_getElem (by simp; omega) fun b h h' => ?_
  have hb : b < buckets.val := by simp at h'; omega
  have := (at_ b hb).1.length_eq
  have here := congrArg (fun l : List (List T) => (l[b]?).map List.length) ov
  simp only [List.getElem_map]
  rw [this]
  simp [hb,rows] at here
  omega

#print axioms bucket_ok
#print axioms ranges_run
end SortParallel
