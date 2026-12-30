import EndShareWrite
import RangeSteps
import ParLaws
import CollectRuns

/-! The whole table: each piece of the sorted names is written into its own room, one after the other or by several threads. -/
open Aeneas Aeneas.Std Result ControlFlow bald_string_tail
open EndShareLines (owns packed last)
namespace EndShareWrite
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun CollectRuns

abbrev Room := Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)
abbrev Range := core.ops.range.Range Std.Usize

theorem adds_join (ls : List Name) {a b c : Nat} (h : a ≤ b) (h' : b ≤ c) : adds ls a c = adds ls a b ++ adds ls b c := by
  by_cases in_ : a ≤ ls.length
  · unfold adds
    have front : ls.take b = ls.take a ++ (ls.drop a).take (b-a) := by
      rw [← List.take_append_drop a (ls.take b), List.take_take, Nat.min_eq_left h, List.drop_take]
    have split : (ls.drop a).take (c-a) = (ls.drop a).take (b-a) ++ (ls.drop b).take (c-b) := by
      rw [show c-a = (b-a)+(c-b) by omega, List.take_add, List.drop_drop, show a+(b-a) = b by omega]
    rw [split, EndShareLines.packed_append]
    congr 2
    rw [front]
    unfold last
    rw [List.getLast?_append]
    cases ((ls.drop a).take (b-a)).getLast? <;> simp
  · unfold adds
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [packed]

/-- Where the names of a piece start, if the sums fit. -/
def Starts (names : Slice (Slice Std.U8)) (sorted : Slice Key) (si : bald_parallel_write.SharedInit Std.U64) (base lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∃ k n, sorted.val[j]? = some k ∧ (lines names sorted)[j]? = some n ∧ ∃ (slot : Std.Usize) (o : Std.U64),
    slot.val = k.2.val ∧ si slot o = true ∧
    (let size := base+(adds (lines names sorted) lo (j+1)).length
     size ≤ Std.Usize.max → n.length+1 ≤ size → o.val = size-1-n.length)

/-- What a job leaves in its room. -/
def Filled (names : Slice (Slice Std.U8)) (sorted : Slice Key) (si : bald_parallel_write.SharedInit Std.U64) (chunks : List Range)
    (bases : List Std.Usize) (i : Nat) (room room' : Room) : Prop :=
  ∃ c base, chunks[i]? = some c ∧ bases[i]? = some base ∧ (adds (lines names sorted) c.start.val c.end.val).length = room.val.length ∧
    room'.val = (adds (lines names sorted) c.start.val c.end.val).map some ∧ Starts names sorted si base.val c.start.val c.end.val

theorem piece_ok {names : Slice (Slice Std.U8)} {sorted : Slice Key} {si : bald_parallel_write.SharedInit Std.U64}
    {chunks : alloc.vec.Vec Range} {bases : alloc.vec.Vec Std.Usize} {i : Std.Usize} {room room' : Room}
    (run : pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call
      (chunks, bases, (names, sorted), (names, sorted), si, sorted) (i, room) = ok room') :
    Filled names sorted si chunks.val bases.val i.val room room' := by
  unfold pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple.call at run
  unbind run with c, h1
  unbind run with c', h2
  unbind run with base, h3
  unbind run with ⟨room1, used⟩, h4
  simp only [uncurry_apply_pair] at run
  unbind run with u, h5
  cases same run
  have copy : c' = c := by
    unfold core.ops.range.CloneRange.clone at h2
    simp [core.clone.CloneUsize] at h2
    exact h2.symm
  subst copy
  obtain ⟨len, small, is, starts⟩ := fill_ok _ rfl (Nat.zero_le _) h4
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  simp only [zero, Nat.zero_add, Nat.add_zero, List.take_zero, List.nil_append] at len is starts
  have all : used.val = room'.val.length := by
    unfold massert at h5
    split at h5
    · next e => rw [e]; rfl
    · simp at h5
  have whole : (adds (lines names sorted) c'.start.val c'.end.val).length = room.val.length := by
    rw [is] at all
    simp at all
    omega
  refine ⟨c', base, index_at h1, index_at h3, whole, ?_, starts⟩
  rw [is, List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- These pieces follow each other from `a` to `b`. -/
def Covers : List Range → Nat → Nat → Prop
  | [], a, b => a = b
  | c :: cs, a, b => c.start.val = a ∧ a ≤ c.end.val ∧ Covers cs c.end.val b

theorem Covers.le : ∀ {cs a b}, Covers cs a b → a ≤ b
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, h => Nat.le_trans h.2.1 (Covers.le h.2.2)

/-- Every row is in one of them. -/
theorem Covers.at_ : ∀ {cs a b}, Covers cs a b → ∀ j, a ≤ j → j < b → ∃ (i : Nat) (c : Range), cs[i]? = some c ∧ c.start.val ≤ j ∧ j < c.end.val
  | [], a, b, h, j, lo, hi => by have : a = b := h; omega
  | c :: cs, a, b, ⟨start, le, rest⟩, j, lo, hi => by
    by_cases first : j < c.end.val
    · exact ⟨0, c, rfl, by omega, first⟩
    · obtain ⟨i, d, at_, one, two⟩ := rest.at_ j (by omega) hi
      exact ⟨i+1, d, by simpa using at_, one, two⟩

/-! ### The rooms -/

theorem cut {room front rear : Room} {size : Std.Usize} {o : Option Room} {back}
    (h : core.slice.Slice.split_off_mut (core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange (core.ops.range.BoundsRangeTo Std.Usize))
      room ⟨size⟩ = ok (o, rear, back)) (is : o = some front) :
    size.val ≤ room.val.length ∧ front.val = room.val.take size.val ∧ rear.val = room.val.drop size.val ∧
      ∀ s t : Room, s.val.length = rear.val.length → t.val.length = front.val.length → (back s (some t)).val = t.val ++ s.val := by
  unfold core.slice.Slice.split_off_mut at h
  unbind h with ⟨kind, n⟩, h1
  unfold core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange.bound at h1
  cases same h1
  simp only [uncurry_apply_pair] at h
  split at h
  rotate_left
  · cases same h; cases is
  next le =>
  cases same h
  cases is
  have cap := room.property
  refine ⟨le, by simp, by simp, fun s t a b => ?_⟩
  simp only [Slice.from_val, List.length_take, List.length_drop] at a b
  dsimp only [Option.getD]
  rw [dite_eq_left (by rw [List.length_append]; omega)]
  simp

/-- The rooms that `pack` cuts off, where each starts, and how the memory looks afterwards. -/
theorem rooms_ok : ∀ (sizes : List Std.Usize) {iter : alloc.vec.into_iter.IntoIter Std.Usize} {back back' : Room → alloc.vec.Vec Room → Room × alloc.vec.Vec Room}
    {room room' : Room} {rooms rooms' : alloc.vec.Vec Room} {bases bases' : alloc.vec.Vec Std.Usize} {base : Std.Usize},
    alloc.vec.Vec.val iter = sizes → pack_loop0 iter back room rooms bases base = ok (room', rooms', bases', back') →
    base.val+room.val.length ≤ Std.Usize.max →
    ∃ (rs : List Room) (bs : List Std.Usize), rooms'.val = rooms.val ++ rs ∧ bases'.val = bases.val ++ bs ∧ rs.length = sizes.length ∧ bs.length = sizes.length ∧
      room'.val.length+(rs.map (·.val.length)).sum = room.val.length ∧
      (∀ (i : Nat) (b : Std.Usize), bs[i]? = some b → b.val = base.val+((rs.take i).map (·.val.length)).sum) ∧
      (∀ (s : Room) (w : alloc.vec.Vec Room) (olds ws : List Room), w.val = olds ++ ws → s.val.length = room'.val.length →
        ws.map (·.val.length) = rs.map (·.val.length) →
        ∃ (s' : Room) (w' : alloc.vec.Vec Room), back' s w = back s' w' ∧ s'.val = (ws.map (·.val)).flatten ++ s.val ∧ w'.val = olds) ∧
      rs.map (·.val.length) = sizes.map (·.val) := by
  intro sizes
  induction sizes with
  | nil =>
    intro iter back back' room room' rooms rooms' bases bases' base is run fits
    unfold pack_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold pack_loop0.body at hx
    unbind hx with ⟨o, it⟩, h1
    have none_ : o = none := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h1
      split at h1
      · cases same h1; rfl
      · next e => rw [is] at e; cases e
    subst none_
    cases same hx
    cases same run
    refine ⟨[], [], by simp, by simp, rfl, rfl, by simp, by simp, fun s w olds ws all len map_ => ⟨s, w, rfl, ?_, ?_⟩, rfl⟩
    · rw [List.map_eq_nil_iff.mp map_]; rfl
    · rw [all, List.map_eq_nil_iff.mp map_, List.append_nil]
  | cons size sizes ih =>
    intro iter back back' room room' rooms rooms' bases bases' base is run fits
    unfold pack_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold pack_loop0.body at hx
    unbind hx with ⟨o, it⟩, h1
    have some_ : o = some size ∧ alloc.vec.Vec.val it = sizes := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h1
      split at h1
      · next e => rw [is] at e; cases e
      · next e => rw [is] at e; cases e; cases same h1; exact ⟨rfl, by simp⟩
    obtain ⟨rfl, tail⟩ := some_
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨o1, room1, back1⟩, h2
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨r, back2⟩, h3
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨rooms1, back3⟩, h4
    simp only [uncurry_apply_pair] at hx
    unbind hx with bases1, h5
    unbind hx with base1, h6
    cases same hx
    have is_ : o1 = some r ∧ back2 = some := by
      unfold core.option.Option.expect_mut core.option.Option.unwrap_mut at h3
      cases o1 with
      | none => simp at h3
      | some v => simpa [eq_comm] using same h3
    obtain ⟨is_, rfl⟩ := is_
    obtain ⟨le, front, rear, join⟩ := cut h2 is_
    unfold alloc.vec.Vec.push_borrowed at h4
    unbind h4 with rooms2, h7
    cases same h4
    have grown := pushed h7
    have next_ := plus (by first | exact .inl h6 | exact .inr h6) (by omega)
    have wide : r.val.length = size.val := by rw [front]; simp; omega
    have left : room1.val.length = room.val.length-size.val := by rw [rear]; simp
    obtain ⟨rs, bs, a, b, c, d, total, e, f, g⟩ := ih tail run (by omega)
    refine ⟨r :: rs, base :: bs, by simp [a, grown], by simp [b, pushed h5], by simp [c], by simp [d], by simp [wide]; omega, ?_, ?_, by simp [wide, g]⟩
    · intro i v at_
      cases i with
      | zero => cases at_; simp
      | succ i => rw [e i v (by simpa using at_), next_]; simp [wide, Nat.add_assoc]
    · intro s w olds ws all len map_
      cases ws with
      | nil => cases map_
      | cons t ws =>
        simp only [List.map_cons, List.cons.injEq] at map_
        obtain ⟨s1, w1, run1, s1_, w1_⟩ := f s w (olds ++ [t]) ws (by rw [all]; simp) len map_.2
        have flat : (ws.map (·.val)).flatten.length = (rs.map (·.val.length)).sum := by
          rw [List.length_flatten, List.map_map, ← map_.2]; rfl
        have joined := join s1 t (by rw [s1_, List.length_append, flat]; omega) map_.1
        rw [run1]
        refine ⟨_, _, rfl, ?_, ?_⟩
        · simp only [w1_, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
          rw [joined, s1_]; simp
        · simp [alloc.vec.Vec.shorter, w1_]

/-! ### All rooms, by one thread or by several -/

/-- Each room was filled by its job. -/
def AllFilled (job : Nat → Room → Room → Prop) (at_ : Nat) (rs rs' : List Room) : Prop :=
  rs'.length = rs.length ∧ ∀ (i : Nat) (r : Room), rs[i]? = some r → ∃ r', rs'[i]? = some r' ∧ job (at_+i) r r'

theorem AllFilled.cons {job at_ r r' rs rs'} (h : job at_ r r') (t : AllFilled job (at_+1) rs rs') : AllFilled job at_ (r :: rs) (r' :: rs') := by
  refine ⟨by simp [t.1], fun i x e => ?_⟩
  cases i with
  | zero => cases e; exact ⟨r', rfl, h⟩
  | succ i =>
    obtain ⟨y, a, b⟩ := t.2 i x (by simpa using e)
    exact ⟨y, by simpa using a, by rwa [show at_+(i+1) = at_+1+i by omega]⟩

variable {names : Slice (Slice Std.U8)} {sorted : Slice Key} {si : bald_parallel_write.SharedInit Std.U64}
  {chunks : alloc.vec.Vec Range} {bases : alloc.vec.Vec Std.Usize}

theorem held (l : List Room) (w : alloc.vec.Vec Room) (h : l.length ≤ Std.Usize.max) :
    (if h : l.length ≤ Std.Usize.max then alloc.vec.Vec.from l h else w).val = l := by
  rw [dite_eq_left h, alloc.vec.Vec.from_val]

theorem serial_ok : ∀ (rs : List Room) {iter iter' : alloc.vec.into_iter.IntoIter Room} {back back' : alloc.vec.into_iter.IntoIter Room → alloc.vec.into_iter.IntoIter Room}
    {i : Std.Usize}, alloc.vec.Vec.val iter = rs → i.val+rs.length ≤ Std.Usize.max →
    pack_loop1 iter back sorted names sorted chunks si bases i = ok (iter', back') →
    ∃ w, back' iter' = back w ∧ AllFilled (Filled names sorted si chunks.val bases.val) i.val rs (alloc.vec.Vec.val w) := by
  intro rs
  induction rs with
  | nil =>
    intro iter iter' back back' i is fits run
    unfold pack_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold pack_loop1.body at hx
    unbind hx with ⟨o, it, back1⟩, h1
    unfold alloc.vec.into_iter.IteratorIntoIter.next_borrowed at h1
    unbind h1 with ⟨first, rest⟩, h2
    have none_ : first = none ∧ alloc.vec.Vec.val rest = [] := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h2
      split at h2
      · next e => cases same h2; exact ⟨rfl, by first | exact is | exact e⟩
      · next e => rw [is] at e; cases e
    obtain ⟨rfl, empty⟩ := none_
    cases same h1
    cases same hx
    cases same run
    exact ⟨_, rfl, by rw [empty], by simp⟩
  | cons r rs ih =>
    intro iter iter' back back' i is fits run
    unfold pack_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold pack_loop1.body at hx
    unbind hx with ⟨o, it, back1⟩, h1
    unfold alloc.vec.into_iter.IteratorIntoIter.next_borrowed at h1
    unbind h1 with ⟨first, rest⟩, h2
    have some_ : first = some r ∧ alloc.vec.Vec.val rest = rs := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h2
      split at h2
      · next e => rw [is] at e; cases e
      · next e => rw [is] at e; cases e; cases same h2; exact ⟨rfl, by simp⟩
    obtain ⟨rfl, tail⟩ := some_
    cases same h1
    simp only [uncurry_apply_pair] at hx
    unbind hx with r', h3
    unbind hx with i', h4
    cases same hx
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have up := plus (by first | exact .inl h4 | exact .inr h4) (by simp at fits; omega)
    rw [one] at up
    obtain ⟨w, final, all⟩ := ih tail (by rw [up]; simp at fits; omega) run
    refine ⟨_, final, ?_⟩
    have size : (r' :: alloc.vec.Vec.val w).length ≤ Std.Usize.max := by rw [List.length_cons, all.1]; simp at fits; omega
    exact cast (congrArg (AllFilled _ _ _) (held _ w size).symm) (.cons (piece_ok h3) (up ▸ all))

attribute [local instance] bald_par.lendsVec

theorem parallel_ok {par : bald_par.Par} {rooms : alloc.vec.Vec Room} {e : rayon.iter.enumerate.Enumerate (rayon.vec.IntoIter Room)}
    (run : rayon.iter.ParallelIterator.for_each.default
      (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
        (rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator Room))
      pack.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeMut20SliceMaybeUninitU8Tuple
      (⟨⟨par, rooms⟩⟩ : rayon.iter.enumerate.Enumerate (rayon.vec.IntoIter Room))
      (chunks, bases, (names, sorted), (names, sorted), si, sorted) = ok e) :
    AllFilled (Filled names sorted si chunks.val bases.val) 0 rooms.val e.base.vec.val := by
  obtain ⟨ys, numbered, vals, nums⟩ := ParLaws.numbered_ok rooms.val 0 (by have := rooms.property; omega)
  obtain ⟨items, drive, all⟩ := ParLaws.gives_enumerate (inst := rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator Room)
    (ParLaws.gives_vec par rooms) numbered
  unfold rayon.iter.ParallelIterator.for_each.default at run
  dsimp only [rayon.iter.ParallelIterator.ForEach.run] at run
  rw [drive, bind_ok] at run
  unbind run with out, h1
  have each_ := each_all h1
  rw [all] at each_
  dsimp only [bald_par.Lends.put] at run
  unbind run with base, h2
  cases same run
  split at h2
  rotate_left
  · simp at h2
  next len =>
  cases same h2
  refine ⟨by simpa using len, fun i r at_ => ?_⟩
  simp only [alloc.vec.Vec.from_val]
  have pair : ∃ n : Std.Usize, ys[i]? = some (n, r) ∧ n.val = i := by
    have one := congrArg (·[i]?) vals
    have two := congrArg (·[i]?) nums
    simp only [List.getElem?_map, at_, Option.map_eq_some_iff] at one two
    obtain ⟨⟨n, r1⟩, here, rfl⟩ := one
    refine ⟨n, here, ?_⟩
    rw [here, List.getElem?_range' (by have := (List.getElem?_eq_some_iff.mp at_).1; simpa using this)] at two
    simpa using two
  obtain ⟨n, one, rfl⟩ := pair
  obtain ⟨lt, two⟩ := List.getElem?_eq_some_iff.mp one
  have lt' : n.val < out.length := by rw [← each_.length_eq]; exact lt
  have ran := (List.forall₂_iff_get.mp each_).2 n.val lt lt'
  simp only [List.get_eq_getElem, two] at ran
  exact ⟨out[n.val], List.getElem?_eq_getElem lt', by simpa using piece_ok ran⟩

/-! ### The pieces -/

theorem covers_ok {n step : Nat} (pos : 0 < step) {a : Nat} {xs : List Std.Usize} (h : RangeSteps.Offsets step n a xs) :
    a ≤ n → ∀ {cs : List Range}, List.Forall₂ (fun x (c : Range) => c.start = x ∧ (x.val < n → c.end.val = min n (x.val+step))) xs cs → Covers cs a n := by
  induction h with
  | nil done => intro le cs all; cases all; exact Nat.le_antisymm le done
  | cons x rest more _ ih =>
    intro le cs all
    cases all with
    | cons one all =>
    refine ⟨by rw [one.1], by rw [one.2 more]; omega, ?_⟩
    rw [one.2 more, Nat.min_comm]
    exact ih (by omega) all

theorem map_length {T R T2 : Type} {inst : core.ops.function.Fn T2 T R} {par : Option bald_par.Par} {items : alloc.vec.Vec T} {f : T2} {out : alloc.vec.Vec R}
    (keeps : ∀ x y f', inst.FnMutInst.call_mut f x = ok (y, f') → f' = f)
    (run : bald_string_tail.map inst par items f = ok out) : out.val.length = items.val.length := by
  unfold bald_string_tail.map at run
  cases par with
  | some par =>
    unbind run with ii, h1
    unbind run with m, h2
    change (ok _ : Result _) = _ at h1
    cases same h1
    cases same h2
    have := ParLaws.collect_map (ParLaws.gives_vec par items) inst f run
    exact (each_all this).length_eq.symm
  | none =>
    unbind run with ii, h1
    unbind run with m, h2
    change (ok _ : Result _) = _ at h1
    cases same h1
    change (ok _ : Result _) = _ at h2
    cases same h2
    exact (collected keeps (.ofVec items) run).length_eq.symm

theorem chunk_size {n : Std.Usize} (h : CHUNK = ok n) : n.val = 2^14 := by
  obtain ⟨m, run, is⟩ := Straight.sizeOne 14#i32 (by decide)
  unfold CHUNK at h
  rw [run] at h
  rw [← same h, is]
  rfl

/-- The pieces of the sorted names, which threads take one by one. -/
theorem chunks_ok {sorted : Slice Key} {step : Std.Usize} (size : step.val = 2^14) (room : sorted.val.length+2^14 ≤ Std.Usize.max)
    {chunks : alloc.vec.Vec Range} (run : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorStepBy (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize))
        pack.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize) (core.iter.traits.collect.FromIteratorVec Range)
      ⟨⟨⟨0#usize, Slice.len sorted⟩, step⟩, sorted⟩ = ok chunks) : Covers chunks.val 0 sorted.val.length := by
  have call : ∀ x c f', pack.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize.call_mut sorted x = ok (c, f') →
      f' = sorted ∧ c.start = x ∧ (x.val < sorted.val.length → c.end.val = min sorted.val.length (x.val+2^14)) := by
    intro x c f' h
    unfold pack.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize.call_mut at h
    unbind h with i1, h1
    unbind h with i2, h2
    unbind h with i3, h3
    cases same h
    refine ⟨rfl, rfl, fun lt => ?_⟩
    have one := chunk_size h1
    have two := plus (by first | exact .inl h2 | exact .inr h2) (by omega)
    rw [lifted h3, core.cmp.impls.OrdUsize.min_val, two, one]
    rfl
  obtain ⟨xs, yields, offs⟩ := RangeSteps.stepped step 0#usize (Slice.len sorted) (by omega) (Nat.zero_le _)
  have all := collected (fn := pack.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize) (fun x y f' h => (call x y f' h).1) yields run
  refine covers_ok (step := 2^14) (by decide) (size ▸ offs) (Nat.zero_le _) (all.imp fun x c h => ?_)
  exact (call x c _ h).2

/-- Rooms with the names of their pieces are the table. -/
theorem table_ok (ls : List Name) : ∀ {cs : List Range} {a b : Nat}, Covers cs a b → ∀ {rs : List Room}, rs.length = cs.length →
    (∀ (i : Nat) (c : Range) (r : Room), cs[i]? = some c → rs[i]? = some r → r.val = (adds ls c.start.val c.end.val).map some) →
    (rs.map (·.val)).flatten = (adds ls a b).map some
  | [], a, b, h, rs, len, _ => by
    have : a = b := h
    subst this
    rw [List.eq_nil_of_length_eq_zero len, adds_self _ (Nat.le_refl _)]; rfl
  | c :: cs, a, b, ⟨start, le, rest⟩, rs, len, all => by
    cases rs with
    | nil => cases len
    | cons r rs =>
      have tail := table_ok ls rest (rs := rs) (by simpa using len) fun i d x one two => all (i+1) d x (by simpa using one) (by simpa using two)
      rw [List.map_cons, List.flatten_cons, tail, all 0 c r rfl rfl, start, ← List.map_append, ← adds_join ls le rest.le]

theorem sizes_ok (ls : List Name) : ∀ {cs : List Range} {a b : Nat}, Covers cs a b → ∀ {rs : List Room}, rs.length = cs.length →
    (∀ (i : Nat) (c : Range) (r : Room), cs[i]? = some c → rs[i]? = some r → r.val.length = (adds ls c.start.val c.end.val).length) →
    ∀ (i : Nat) (c : Range), cs[i]? = some c → a ≤ c.start.val ∧ c.end.val ≤ b ∧ ((rs.take i).map (·.val.length)).sum = (adds ls a c.start.val).length
  | [], a, b, h, rs, len, _, i, c, at_ => by cases at_
  | d :: cs, a, b, ⟨start, le, rest⟩, rs, len, all, i, c, at_ => by
    cases rs with
    | nil => cases len
    | cons r rs =>
      cases i with
      | zero => cases at_; exact ⟨by omega, rest.le, by rw [start, adds_self _ (Nat.le_refl _)]; rfl⟩
      | succ i =>
        obtain ⟨one, two, three⟩ := sizes_ok ls rest (rs := rs) (by simpa using len)
          (fun i d x one two => all (i+1) d x (by simpa using one) (by simpa using two)) i c (by simpa using at_)
        refine ⟨by omega, two, ?_⟩
        rw [List.take_succ_cons, List.map_cons, List.sum_cons, three, all 0 d r rfl rfl, start, ← List.length_append, ← adds_join ls le one]

theorem settled {T : Type} : ∀ {l : List (Option T)}, l.all (·.isSome) = true → ∀ i : Nat, (l.filterMap id)[i]? = (l[i]?).join
  | [], _, i => rfl
  | none :: _, h, _ => by simp at h
  | some x :: l, h, i => by
    cases i with
    | zero => rfl
    | succ i => simpa using settled (by simpa using h) i

theorem kept_length {T : Type} : ∀ {l : List (Option T)}, l.all (·.isSome) = true → (l.filterMap id).length = l.length
  | [], _ => rfl
  | none :: _, h => by simp at h
  | some x :: l, h => by simpa using kept_length (by simpa using h)

theorem assumed {T : Type} {v : bald_parallel_write.UninitVec T} {out : alloc.vec.Vec T} (h : bald_parallel_write.UninitVec.assume_init v = ok out) :
    v.val.all (·.isSome) = true ∧ out.val = v.val.filterMap id := by
  unfold bald_parallel_write.UninitVec.assume_init at h
  split at h
  · next yes => cases same h; exact ⟨yes, Slice.from_val _ _⟩
  · simp at h

/-- The writer says what the slots hold in the end. -/
def Honest : Prop := ∀ (v : bald_parallel_write.UninitVec Std.U64) final back, bald_parallel_write.UninitVec.writer v = ok (final, back) →
  ∀ slot o, final slot o = true → (back final).val[slot.val]? = some (some o)

/-- **The table:** `start` bytes, then the names that own their bytes, and no more. Each name is where its entry says. -/
theorem pack_ok (honest : Honest (σ := σ)) {par : Option bald_par.Par} {names : Slice (Slice Std.U8)} {sorted : Slice Key} {start : Std.Usize}
    (small : sorted.val.length+2^14 ≤ Std.Usize.max)
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U64} (run : pack par names sorted start = ok (bytes, offsets)) :
    ∃ front, front.length = start.val ∧ bytes.val = front ++ packed 0#u8 none (lines names sorted) ∧
      ∀ j, j < sorted.val.length → ∃ (k : Key) (n : Name) (o : Std.U64), sorted.val[j]? = some k ∧ (lines names sorted)[j]? = some n ∧
        offsets.val[k.2.val]? = some o ∧ o.val = start.val+(packed 0#u8 none ((lines names sorted).take (j+1))).length-1-n.length := by
  unfold pack at run
  unbind run with step, h1
  unbind run with sb, h2
  unbind run with m, h3
  unbind run with chunks, h4
  unbind run with v, h5
  unbind run with sizes, h6
  unbind run with i2, h7
  unbind run with i3, h8
  unbind run with i4, h9
  unbind run with strings, h10
  unbind run with slots, h11
  unbind run with ⟨final, back1⟩, h12
  simp only [uncurry_apply_pair] at run
  unbind run with ⟨s1, back2⟩, h13
  simp only [uncurry_apply_pair] at run
  unbind run with ⟨⟨head, room⟩, back3⟩, h14
  simp only [uncurry_apply_pair] at run
  unbind run with mu, h15
  unbind run with head1, h16
  unbind run with iter, h17
  unbind run with ⟨room1, rooms1, bases1, back⟩, h18
  simp only [uncurry_apply_pair] at run
  have step_ := chunk_size h1
  have covers : Covers chunks.val 0 sorted.val.length := by
    unfold core.iter.traits.iterator.Iterator.step_by.trait_default core.iter.traits.iterator.Iterator.step_by.default at h2
    split at h2
    · simp at h2
    cases same h2
    cases same h3
    exact chunks_ok step_ small h4
  have counts : sizes.val.length = chunks.val.length := by
    rw [map_length (fun x y f' h => by
      unfold pack.closure_3.Insts.CoreOpsFunctionFnTupleRangeUsizeUsize pack.closure_3.Insts.CoreOpsFunctionFnMutTupleRangeUsizeUsize
        pack.closure_3.Insts.CoreOpsFunctionFnMutTupleRangeUsizeUsize.call_mut at h
      unbind h with w, h'
      exact (Prod.mk.inj (same h)).2.symm) h6]
    unfold alloc.vec.CloneVec.clone at h5
    unbind h5 with w, h5'
    cases same h5
    exact Slice.clone_length h5'
  cases same h13
  cases same h17
  have cut_ : start.val ≤ strings.val.length ∧ head.val.length = start.val ∧ room.val.length = strings.val.length-start.val ∧
      ∀ a b : Room, a.val.length = start.val → b.val.length = strings.val.length-start.val → (back3 (a, b)).val = a.val ++ b.val := by
    unfold core.slice.Slice.split_at_mut at h14
    split at h14
    rotate_left
    · simp at h14
    next le =>
    have le : start.val ≤ strings.val.length := by simpa using le
    have := same h14
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := this
    refine ⟨le, by simp [le], by simp, fun a b one two => ?_⟩
    dsimp only
    rw [dite_eq_left (by constructor <;> simp [Slice.length, one, two, le])]
    simp
  obtain ⟨le, head_, room_, join⟩ := cut_
  have cap := strings.property
  obtain ⟨rs, bs, a, b, c, d, total, base_, final_, widths⟩ := rooms_ok sizes.val rfl h18 (by omega)
  -- The table is as long as its parts.
  have none_ : room1.val = [] := by
    have all_ := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref sizes) 0
    rw [List.drop_zero, show (alloc.vec.Vec.deref sizes).val = sizes.val from Slice.from_val _ _] at all_
    cases same h7
    obtain ⟨sum, one, two, value⟩ := all_.sumUsize (by rw [← widths]; omega)
    have sum_ : i3 = sum := by first | exact same (h8.symm.trans one) | exact same (h8.symm.trans two)
    have most : i4.val ≤ start.val+i3.val := by
      first
        | (have both := UScalar.add_equiv start i3
           rw [h9] at both
           exact Nat.le_of_eq both.2.1)
        | (cases lifted h9
           exact Nat.le_trans (Nat.le_of_eq (Std.Usize.wrapping_add_val_eq start i3)) (Nat.mod_le _ _))
    have long : strings.val.length = i4.val := by
      have := same h10
      rw [← this]; simp
    rw [← widths] at value
    exact List.eq_nil_of_length_eq_zero (by rw [sum_, value] at most; omega)
  have empty : ∀ (T : Type) (n : Std.Usize), (alloc.vec.Vec.with_capacity T n).val = [] := fun T n => by simp [alloc.vec.Vec.with_capacity]
  rw [empty, List.nil_append] at a b
  have head1_ : head1.val.length = start.val := by
    rw [← head_]
    unfold core.slice.Slice.fill at h16
    unbind h16 with ⟨l, len⟩, h16'
    rw [← same h16]
    simpa using len
  have ended : ∃ (w : alloc.vec.Vec Room) (v1 : alloc.vec.Vec Std.U8), AllFilled (Filled names sorted final chunks.val bases1.val) 0 rooms1.val w.val ∧
      bald_parallel_write.UninitVec.assume_init (back3 (head1, (back room1 w).1)) = ok v1 ∧ v1 = bytes ∧
      bald_parallel_write.UninitVec.assume_init (back1 final) = ok offsets := by
    cases par with
    | none =>
      dsimp only at run
      unbind run with ⟨it, back4⟩, h19
      simp only [uncurry_apply_pair] at run
      unbind run with ⟨ii, back5⟩, h20
      simp only [uncurry_apply_pair] at run
      unbind run with v1, h21
      unbind run with v2, h22
      cases same h19
      cases same run
      obtain ⟨w, is, all⟩ := serial_ok rooms1.val rfl (by simp) h20
      refine ⟨w, _, all, ?_, rfl, h22⟩
      rw [← h21, is]; rfl
    | some par =>
      dsimp only at run
      unbind run with ⟨it, back4⟩, h19
      simp only [uncurry_apply_pair] at run
      unbind run with ⟨e, back5⟩, h20
      simp only [uncurry_apply_pair] at run
      unbind run with e1, h21
      unbind run with v1, h22
      unbind run with v2, h23
      cases same h19
      cases same h20
      cases same run
      exact ⟨e1.base.vec, _, parallel_ok h21, h22, rfl, h23⟩
  obtain ⟨w, v1, filled, done_, rfl, done'⟩ := ended
  rw [a] at filled
  have job : ∀ (i : Nat) (c : Range) (r : Room), chunks.val[i]? = some c → w.val[i]? = some r →
      r.val = (adds (lines names sorted) c.start.val c.end.val).map some := by
    intro i c r one two
    obtain ⟨r0, zero⟩ : ∃ r0, rs[i]? = some r0 := by
      have := (List.getElem?_eq_some_iff.mp two).1
      exact ⟨_, List.getElem?_eq_getElem (by rw [← filled.1]; exact this)⟩
    obtain ⟨r1, same_, c1, base, three, -, -, five, -⟩ := filled.2 i r0 zero
    cases same_.symm.trans two
    rw [Nat.zero_add] at three
    cases three.symm.trans one
    exact five
  have length : ∀ (i : Nat) (c : Range) (r : Room), chunks.val[i]? = some c → rs[i]? = some r →
      r.val.length = (adds (lines names sorted) c.start.val c.end.val).length := by
    intro i c r one two
    obtain ⟨r1, -, c1, base, three, -, four, -, -⟩ := filled.2 i r two
    rw [Nat.zero_add] at three
    cases three.symm.trans one
    exact four.symm
  have many : rs.length = chunks.val.length := c.trans counts
  have table := table_ok (lines names sorted) covers (rs := w.val) (filled.1.trans many) job
  have sizes_ := sizes_ok (lines names sorted) covers many length
  have same_sizes : w.val.map (·.val.length) = rs.map (·.val.length) := by
    refine List.ext_getElem (by simp [filled.1]) fun i one two => ?_
    simp only [List.length_map] at one two
    simp only [List.getElem_map]
    have cs := List.getElem?_eq_getElem (l := chunks.val) (i := i) (by omega)
    rw [job i _ _ cs (List.getElem?_eq_getElem one), List.length_map, length i _ _ cs (List.getElem?_eq_getElem two)]
  obtain ⟨s2, w2, back_, s2_, -⟩ := final_ room1 w [] w.val rfl rfl same_sizes
  rw [show back room1 w = (s2, w2) from back_] at done_
  dsimp only at done_
  have lines_ : (lines names sorted).length = sorted.val.length := by simp [lines]
  have whole : adds (lines names sorted) 0 sorted.val.length = packed 0#u8 none (lines names sorted) := by
    unfold adds
    rw [List.drop_zero, Nat.sub_zero, ← lines_, List.take_length]; rfl
  rw [table, whole] at s2_
  have flat : (w.val.map (·.val)).flatten.length = (rs.map (·.val.length)).sum := by
    rw [List.length_flatten, List.map_map, ← same_sizes]; rfl
  rw [table, whole, List.length_map] at flat
  have joined := join head1 s2 head1_ (by rw [s2_, List.length_append, List.length_map]; omega)
  obtain ⟨all_, is⟩ := assumed done_
  rw [joined, s2_] at all_ is
  refine ⟨head1.val.filterMap id, ?_, ?_, fun j lt => ?_⟩
  · have ready : head1.val.all (·.isSome) = true := by
      rw [List.all_append, Bool.and_eq_true] at all_; exact all_.1
    rw [← head1_]
    exact kept_length ready
  · rw [is, none_, List.append_nil, List.filterMap_append]
    simp [List.filterMap_map]
  · obtain ⟨i, c, at_, lo, hi⟩ := covers.at_ j (Nat.zero_le _) lt
    obtain ⟨r, room_at⟩ : ∃ r, rs[i]? = some r := ⟨_, List.getElem?_eq_getElem (by rw [many]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨r1, -, c1, base, one, two, -, -, starts⟩ := filled.2 i r room_at
    rw [Nat.zero_add] at one two
    cases one.symm.trans at_
    obtain ⟨k, n, key, line, slot, o, slot_, wrote, value⟩ := starts j lo hi
    refine ⟨k, n, o, key, line, ?_, ?_⟩
    · obtain ⟨all', is'⟩ := assumed done'
      rw [is', settled all', ← slot_, honest _ _ _ h12 slot o wrote]; rfl
    · obtain ⟨-, -, before⟩ := sizes_ i c at_
      have base' := base_ i base (by rw [← b]; exact two)
      rw [before] at base'
      have upto : adds (lines names sorted) 0 (j+1) = packed 0#u8 none ((lines names sorted).take (j+1)) := by
        unfold adds; rw [List.drop_zero, Nat.sub_zero]; rfl
      have join_ := adds_join (lines names sorted) (Nat.zero_le c.start.val) (show c.start.val ≤ j+1 by omega)
      have rest_ := adds_join (lines names sorted) (Nat.zero_le (j+1)) (show j+1 ≤ sorted.val.length by omega)
      rw [whole, upto] at rest_
      rw [upto] at join_
      have l1 := congrArg List.length join_
      have l2 := congrArg List.length rest_
      rw [List.length_append] at l1 l2
      have := (EndShareLines.place 0#u8 (lines names sorted) line rfl).1
      have := value (by omega) (by omega)
      omega

#print axioms pack_ok

end EndShareWrite
