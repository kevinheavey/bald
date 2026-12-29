import WasmReachWalk

/-! The members of archives before the walk: those that have a live definition already, and the others, which wait for one. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem range_get {α : Type} {v : alloc.vec.Vec α} {a b : Std.Usize} {s}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v ⟨a, b⟩ = ok s) : s.val = v.val.slice a.val b.val := by
  have inside : a.val ≤ b.val ∧ b.val ≤ v.val.length := by
    by_contra out
    change core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ v.slice = _ at h
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index at h
    split at h
    next x => simp only [UScalar.le_equiv] at x; exact out ⟨x.1, x.2⟩
    · simp at h
  obtain ⟨_, run, one, _⟩ := Straight.result (alloc.vec.Vec.index_Range_spec v ⟨a, b⟩ inside.1 inside.2)
  cases ok_inj (h.symm.trans run)
  exact one

theorem table_get {t : Table} {r c : Std.Usize} {o} (run : bald_ragged_table.RaggedTable.get t r = ok o)
    (h : ∃ n, Table.at? t r.val c.val = some n ∧ t.entries.val[n]? = some true) : ∃ s, o = some s ∧ s.val[c.val]? = some true := by
  obtain ⟨n, place, on⟩ := h
  unfold Table.at? at place
  split at place <;> try cases place
  rename_i i j hi hj
  split at place
  swap
  · cases place
  next lt =>
  cases Option.some.inj place
  have far := (List.getElem?_eq_some_iff.mp hj).1
  unfold bald_ragged_table.RaggedTable.get at run
  obtain ⟨m, hm, run⟩ := bound run
  have big : r < m := by
    unfold bald_ragged_table.RaggedTable.row_count at hm
    rw [← ok_inj hm]
    have len : (Slice.len t.starts).val = t.starts.val.length := by simp
    have : (core.num.Usize.saturating_sub (Slice.len t.starts) 1#usize).val = t.starts.val.length-1 := by
      simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, UScalar.ofNat]
      have len : (Slice.len t.starts).bv.toNat = t.starts.val.length := len
      have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
      rw [BitVec.toNat_ofNat, one, len]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by rw [← len]; exact (Slice.len t.starts).bv.isLt))
    change r.val < _
    omega
  rw [ite_eq_left big] at run
  obtain ⟨s, hs, run⟩ := bound run
  refine ⟨s, (ok_inj run).symm, ?_⟩
  unfold bald_ragged_table.RaggedTable.row at hs
  obtain ⟨i', hi', hs⟩ := bound hs
  obtain ⟨r1, hr, hs⟩ := bound hs
  obtain ⟨j', hj', hs⟩ := bound hs
  cases Option.some.inj ((index_ok hi').symm.trans hi)
  have most := t.starts.property
  have next : r1.val = r.val+1 := by
    obtain ⟨z, one, two, val⟩ := Straight.plusSize r 1#usize (by change _+1 ≤ _; omega)
    have : r1 = z := by
      first
      | exact ok_inj (hr.symm.trans one)
      | (rw [← ok_inj hr]; exact two)
    rw [this, val]; rfl
  have hj' := index_ok hj'
  rw [next, hj] at hj'
  cases hj'
  rw [range_get hs]
  simp only [List.slice, List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left (by omega)]
  exact on

theorem contains_held {s : Reachable} {p : Ref} {b} (good : Good s) (run : bald_wasm_values.reachable.Reachable.contains s p = ok b)
    (h : held s p) : b = true := by
  have table : ∀ {t : Table} {o o1 o2 : _} {b : Bool} , bald_ragged_table.RaggedTable.get t p.1 = ok o →
      (∃ n, Table.at? t p.1.val p.2.val = some n ∧ t.entries.val[n]? = some true) →
      (∀ s, o = some s → o1 = s.val[p.2.val]?) → core.option.Option.copied core.marker.CopyBool o1 = ok o2 →
      ok (core.option.Option.unwrap_or o2 false) = ok b → b = true := by
    intro t o o1 o2 b h1 h h2 h3 h4
    obtain ⟨s, rfl, on⟩ := table_get h1 h
    rw [h2 s rfl, on] at h3
    simp [core.option.Option.copied] at h3
    subst h3
    simpa [core.option.Option.unwrap_or] using h4.symm
  unfold bald_wasm_values.reachable.Reachable.contains at run
  cases s with
  | Ordered set =>
    dsimp only [uncurry] at run
    unfold bald_ragged_table.RaggedSet.contains at run
    obtain ⟨o, h1, run⟩ := bound run
    obtain ⟨o1, h2, run⟩ := bound run
    obtain ⟨o2, h3, run⟩ := bound run
    refine table h1 h (fun s e => ?_) h3 run
    subst e
    simpa [core.option.Option.and_then, bald_ragged_table.RaggedSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceBoolOptionShared3Bool.call_once,
      core.slice.Slice.get] using h2.symm
  | Dense t n =>
    dsimp only [uncurry] at run
    obtain ⟨o, h1, run⟩ := bound run
    obtain ⟨o1, h2, run⟩ := bound run
    obtain ⟨o2, h3, run⟩ := bound run
    refine table h1 h (fun s e => ?_) h3 run
    subst e
    simpa [core.option.Option.and_then, bald_wasm_values.reachable.Reachable.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceBoolOptionShared3Bool.call_once,
      core.slice.Slice.get] using h2.symm
  | Bits rows words count =>
    obtain ⟨n, w, place, hw, on⟩ := h
    dsimp only [uncurry] at run
    obtain ⟨o, h1, run⟩ := bound run
    unfold bit? at place
    split at place <;> try cases place
    rename_i base len hr
    split at place
    swap
    · cases place
    next lt =>
    cases Option.some.inj place
    have h1 : o = some (base, len) := by
      have : ok (rows.val[p.1.val]?) = ok o := by simpa [core.slice.Slice.get, alloc.vec.Vec.deref] using h1
      rw [← ok_inj this, hr]
    subst h1
    simp only [core.option.Option.is_some_and] at run
    unfold bald_wasm_values.reachable.Reachable.contains.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2PairUsizeUsizeBool.call_once at run
    simp only [uncurry] at run
    have short : p.2 < len := lt
    rw [ite_eq_left short] at run
    obtain ⟨i2, h2, run⟩ := bound run
    obtain ⟨_, div, val2⟩ := Straight.result (Std.Usize.div_spec p.2 (y := 64#usize) (by simp))
    cases ok_inj (h2.symm.trans div)
    have val2 : i2.val = p.2.val/64 := by simpa using val2
    obtain ⟨i3, h3, run⟩ := bound run
    have room := good.2 _ (List.mem_of_getElem? hr)
    dsimp only at room
    have most := words.property
    have val3 : i3.val = base.val+p.2.val/64 := by
      obtain ⟨z, one, two, val⟩ := Straight.plusSize base i2 (by rw [val2]; omega)
      have : i3 = z := by
        first
        | exact ok_inj (h3.symm.trans one)
        | (rw [← ok_inj h3]; exact two)
      rw [this, val, val2]
    obtain ⟨w', h4, run⟩ := bound run
    have h4 := vec_ok h4
    rw [val3, show base.val+p.2.val/64 = (base.val*64+p.2.val)/64 by omega, hw] at h4
    cases h4
    obtain ⟨i4, h5, run⟩ := bound run
    obtain ⟨_, rem, val4⟩ := Straight.result (Std.Usize.rem_spec p.2 (y := 64#usize) (by simp))
    cases ok_inj (h5.symm.trans rem)
    have val4 : i4.val = p.2.val%64 := by simpa using val4
    obtain ⟨bit, h6, run⟩ := bound run
    have small : p.2.val%64 < 64 := Nat.mod_lt _ (by decide)
    have bit_ : bit.bv = 1#64 <<< (p.2.val%64) := by
      first
      | (have h6 : UScalar.shiftLeft 1#u64 i4.val = _ := h6
         simp only [UScalar.shiftLeft, val4, UScalarTy.numBits, small, ite_true] at h6
         rw [← ok_inj h6]; rfl)
      | (have same : (UScalar.cast .U32 i4 : Std.U32).val = p.2.val%64 := by
           rw [UScalar.cast_val_eq, val4]
           exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
         have h6 := ok_inj h6
         rw [Straight.shlU64By _ _ (by rw [same]; exact small), same] at h6
         rw [← h6]; rfl)
    obtain ⟨i5, h7, run⟩ := bound run
    have h7 : i5.bv = (w.bv &&& (1#64 <<< (p.2.val%64)) : BitVec 64) := by rw [← bit_, ← ok_inj h7]; rfl
    rw [show (base.val*64+p.2.val)%64 = p.2.val%64 by omega] at on
    rw [← ok_inj run, bne_iff_ne]
    intro zero
    have e : i5.bv.getLsbD (p.2.val%64) = true := by
      rw [h7]
      change (w.bv &&& (1#64 <<< (p.2.val%64)) : BitVec 64).getLsbD _ = true
      rw [BitVec.getLsbD_and, on]
      simp [small]
    rw [zero] at e
    exact absurd (show (0#64).getLsbD (p.2.val%64) = true from e) (by simp)

theorem table_from {t : Table} {r c : Std.Usize} {s} (run : bald_ragged_table.RaggedTable.get t r = ok (some s)) (on : s.val[c.val]? = some true) :
    ∃ n, Table.at? t r.val c.val = some n ∧ t.entries.val[n]? = some true := by
  unfold bald_ragged_table.RaggedTable.get at run
  obtain ⟨m, _, run⟩ := bound run
  split at run
  swap
  · cases ok_inj run
  obtain ⟨s', hs, run⟩ := bound run
  cases ok_inj run
  unfold bald_ragged_table.RaggedTable.row at hs
  obtain ⟨i, hi, hs⟩ := bound hs
  obtain ⟨r1, hr, hs⟩ := bound hs
  obtain ⟨j, hj, hs⟩ := bound hs
  have hi := index_ok hi
  have hj := index_ok hj
  have most := t.starts.property
  have far := (List.getElem?_eq_some_iff.mp hi).1
  have next : r1.val = r.val+1 := by
    obtain ⟨z, one, two, val⟩ := Straight.plusSize r 1#usize (by change _+1 ≤ _; omega)
    have : r1 = z := by
      first
      | exact ok_inj (hr.symm.trans one)
      | (rw [← ok_inj hr]; exact two)
    rw [this, val]; rfl
  rw [next] at hj
  rw [range_get hs] at on
  simp only [List.slice, List.getElem?_take, List.getElem?_drop] at on
  split at on
  swap
  · cases on
  next lt =>
  refine ⟨i.val+c.val, ?_, on⟩
  unfold Table.at?
  rw [hi, hj]
  dsimp only
  rw [ite_eq_left (by omega)]

/-- And only what is marked is found. -/
theorem contains_marked {s : Reachable} {p : Ref} (good : Good s) (run : bald_wasm_values.reachable.Reachable.contains s p = ok true) : held s p := by
  have table : ∀ {t : Table} {o o1 o2 : _}, bald_ragged_table.RaggedTable.get t p.1 = ok o →
      (∀ s, o = some s → o1 = s.val[p.2.val]?) → (o = none → o1 = none) → core.option.Option.copied core.marker.CopyBool o1 = ok o2 →
      ok (core.option.Option.unwrap_or o2 false) = ok true → ∃ n, Table.at? t p.1.val p.2.val = some n ∧ t.entries.val[n]? = some true := by
    intro t o o1 o2 h1 h2 h2' h3 h4
    cases o with
    | none =>
      rw [h2' rfl] at h3
      simp [core.option.Option.copied] at h3
      subst h3
      simp [core.option.Option.unwrap_or] at h4
    | some s =>
      rw [h2 s rfl] at h3
      refine table_from h1 ?_
      cases e : s.val[p.2.val]? with
      | none =>
        simp [e, core.option.Option.copied] at h3
        subst h3
        simp [core.option.Option.unwrap_or] at h4
      | some b =>
        simp [e, core.option.Option.copied] at h3
        subst h3
        simp [core.option.Option.unwrap_or] at h4
        rw [h4]
  unfold bald_wasm_values.reachable.Reachable.contains at run
  cases s with
  | Ordered set =>
    dsimp only [uncurry] at run
    unfold bald_ragged_table.RaggedSet.contains at run
    obtain ⟨o, h1, run⟩ := bound run
    obtain ⟨o1, h2, run⟩ := bound run
    obtain ⟨o2, h3, run⟩ := bound run
    refine table h1 (fun s e => ?_) (fun e => ?_) h3 run <;> subst e <;>
    simpa [core.option.Option.and_then, bald_ragged_table.RaggedSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceBoolOptionShared3Bool.call_once,
      core.slice.Slice.get] using h2.symm
  | Dense t n =>
    dsimp only [uncurry] at run
    obtain ⟨o, h1, run⟩ := bound run
    obtain ⟨o1, h2, run⟩ := bound run
    obtain ⟨o2, h3, run⟩ := bound run
    refine table h1 (fun s e => ?_) (fun e => ?_) h3 run <;> subst e <;>
    simpa [core.option.Option.and_then, bald_wasm_values.reachable.Reachable.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceBoolOptionShared3Bool.call_once,
      core.slice.Slice.get] using h2.symm
  | Bits rows words count =>
    dsimp only [uncurry] at run
    obtain ⟨o, h1, run⟩ := bound run
    have h1 : o = rows.val[p.1.val]? := by
      have : ok (rows.val[p.1.val]?) = ok o := by simpa [core.slice.Slice.get, alloc.vec.Vec.deref] using h1
      exact (ok_inj this).symm
    cases hr : rows.val[p.1.val]? with
    | none => rw [hr] at h1; subst h1; simp [core.option.Option.is_some_and] at run
    | some row =>
    obtain ⟨base, len⟩ := row
    rw [hr] at h1
    subst h1
    simp only [core.option.Option.is_some_and] at run
    unfold bald_wasm_values.reachable.Reachable.contains.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2PairUsizeUsizeBool.call_once at run
    simp only [uncurry] at run
    split at run
    swap
    · cases ok_inj run
    next lt =>
    obtain ⟨i2, h2, run⟩ := bound run
    obtain ⟨_, div, val2⟩ := Straight.result (Std.Usize.div_spec p.2 (y := 64#usize) (by simp))
    cases ok_inj (h2.symm.trans div)
    have val2 : i2.val = p.2.val/64 := by simpa using val2
    obtain ⟨i3, h3, run⟩ := bound run
    have room := good.2 _ (List.mem_of_getElem? hr)
    dsimp only at room
    have most := words.property
    have lt : p.2.val < len.val := lt
    have val3 : i3.val = base.val+p.2.val/64 := by
      obtain ⟨z, one, two, val⟩ := Straight.plusSize base i2 (by rw [val2]; omega)
      have : i3 = z := by
        first
        | exact ok_inj (h3.symm.trans one)
        | (rw [← ok_inj h3]; exact two)
      rw [this, val, val2]
    obtain ⟨w, h4, run⟩ := bound run
    have h4 := vec_ok h4
    rw [val3] at h4
    obtain ⟨i4, h5, run⟩ := bound run
    obtain ⟨_, rem, val4⟩ := Straight.result (Std.Usize.rem_spec p.2 (y := 64#usize) (by simp))
    cases ok_inj (h5.symm.trans rem)
    have val4 : i4.val = p.2.val%64 := by simpa using val4
    obtain ⟨bit, h6, run⟩ := bound run
    have small : p.2.val%64 < 64 := Nat.mod_lt _ (by decide)
    have bit_ : bit.bv = 1#64 <<< (p.2.val%64) := by
      first
      | (have h6 : UScalar.shiftLeft 1#u64 i4.val = _ := h6
         simp only [UScalar.shiftLeft, val4, UScalarTy.numBits, small, ite_true] at h6
         rw [← ok_inj h6]; rfl)
      | (have same : (UScalar.cast .U32 i4 : Std.U32).val = p.2.val%64 := by
           rw [UScalar.cast_val_eq, val4]
           exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
         have h6 := ok_inj h6
         rw [Straight.shlU64By _ _ (by rw [same]; exact small), same] at h6
         rw [← h6]; rfl)
    obtain ⟨i5, h7, run⟩ := bound run
    have h7 : i5.bv = (w.bv &&& (1#64 <<< (p.2.val%64)) : BitVec 64) := by rw [← bit_, ← ok_inj h7]; rfl
    have run := ok_inj run
    rw [bne_iff_ne] at run
    refine ⟨base.val*64+p.2.val, w, ?_, by rw [show (base.val*64+p.2.val)/64 = base.val+p.2.val/64 by omega]; exact h4, ?_⟩
    · unfold bit?
      rw [hr]
      dsimp only
      rw [ite_eq_left lt]
    · rw [show (base.val*64+p.2.val)%64 = p.2.val%64 by omega]
      by_contra off
      refine run (UScalar.eq_of_val_eq ?_)
      have : i5.bv = 0#64 := by
        rw [h7]
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
        by_cases e : k = p.2.val%64
        · subst e; simp [Bool.eq_false_iff.mpr off]
        · by_cases lt : k < p.2.val%64
          · simp [lt]
          · have : (1#64).getLsbD (k-p.2.val%64) = false := by
              rw [BitVec.getLsbD_one]; simp; omega
            simp [this]
      change i5.bv.toNat = 0
      rw [this]; rfl

omit [Calls σ] in
theorem touched_exact {m : Marks} {o : Object} {oi : Std.Usize} (good : Good m.symbols) (run : reach.touched m o oi = ok false) :
    ∀ (si : Std.Usize) s, o.symbols.val[si.val]? = some s → ¬Undefined s → ¬held m.symbols (oi, si) := by
  unfold reach.touched at run
  obtain ⟨it, h1, run⟩ := bound run
  obtain ⟨it1, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold reach.touched_loop at run
  refine PartialLoop.returns (fun it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Symbol) =>
      it.iter.slice.val = o.symbols.val ∧ it.count.val = it.iter.i ∧
      ∀ (si : Std.Usize) s, si.val < it.iter.i → o.symbols.val[si.val]? = some s → ¬Undefined s → ¬held m.symbols (oi, si))
    (fun b => b = false → ∀ (si : Std.Usize) s, o.symbols.val[si.val]? = some s → ¬Undefined s → ¬held m.symbols (oi, si)) ?_
    ⟨by simp [alloc.vec.Vec.deref], rfl, fun si _ lt => by dsimp only at lt; omega⟩ run rfl
  rintro it x ⟨same, count, past⟩ step
  unfold reach.touched_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨s1, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact fun _ si s hs => past si s (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hs).1 out) hs
  rw [same] at at_
  simp only [uncurry] at step
  obtain ⟨b, hu, step⟩ := bound step
  have finish : (¬Undefined s1 → ¬held m.symbols (oi, it.count)) → it1.iter.slice.val = o.symbols.val ∧ it1.count.val = it1.iter.i ∧
      ∀ (si : Std.Usize) s, si.val < it1.iter.i → o.symbols.val[si.val]? = some s → ¬Undefined s → ¬held m.symbols (oi, si) := by
    intro now
    refine ⟨by rw [next]; exact same, by rw [count1, next], fun si s lt hs own => ?_⟩
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
    · exact past si s lt hs own
    · have : si = it.count := UScalar.eq_of_val_eq (by rw [e, count])
      subst this
      rw [e] at hs
      cases Option.some.inj (hs.symm.trans at_)
      exact now own
  split at step
  next u =>
    cases ok_inj step
    exact finish fun own => (own ((undefined_ok hu).mp u)).elim
  next =>
    obtain ⟨b1, hc, step⟩ := bound step
    split at step
    next => cases ok_inj step; exact fun e => by cases e
    next no =>
      cases ok_inj step
      exact finish fun _ h => no (contains_held good hc h)

omit [Calls σ] in
/-- A member that counts as live has a live definition. -/
theorem touched_live {m : Marks} {o : Object} {oi : Std.Usize} (good : Good m.symbols) (run : reach.touched m o oi = ok true) :
    ∃ (si : Std.Usize) (s : Symbol), o.symbols.val[si.val]? = some s ∧ ¬Undefined s ∧ held m.symbols (oi, si) := by
  unfold reach.touched at run
  obtain ⟨it, h1, run⟩ := bound run
  obtain ⟨it1, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold reach.touched_loop at run
  refine PartialLoop.returns (fun it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Symbol) =>
      it.iter.slice.val = o.symbols.val ∧ it.count.val = it.iter.i)
    (fun b => b = true → ∃ (si : Std.Usize) (s : Symbol), o.symbols.val[si.val]? = some s ∧ ¬Undefined s ∧ held m.symbols (oi, si)) ?_
    ⟨by simp [alloc.vec.Vec.deref], rfl⟩ run rfl
  rintro it x ⟨same, count⟩ step
  unfold reach.touched_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, _⟩ | ⟨s1, rfl, at_, next, count1⟩
  · cases ok_inj step
    exact nofun
  rw [same] at at_
  simp only [uncurry] at step
  have again : it1.iter.slice.val = o.symbols.val ∧ it1.count.val = it1.iter.i := ⟨by rw [next]; exact same, by rw [count1, next]⟩
  obtain ⟨b, hu, step⟩ := bound step
  split at step
  next => cases ok_inj step; exact again
  next own =>
    obtain ⟨b1, hc, step⟩ := bound step
    split at step
    next yes =>
      subst yes
      cases ok_inj step
      exact fun _ => ⟨it.count, s1, by rw [count]; exact at_, mt (undefined_ok hu).mpr own, contains_marked good hc⟩
    next => cases ok_inj step; exact again

omit [Calls σ] in
/-- **Before the walk, each of the pending members waits, unless it has a live definition.** -/
theorem members_exact {objects : Slice Object} {pending : Slice Std.Usize} {m : Marks} {a : reach.Members} (good : Good m.symbols)
    (run : reach.members m objects pending = ok a) : Waits objects.val m a.waiting ∧
      (∀ i ∈ pending.val, a.waiting.val[i.val]? = some true ∨ i ∈ a.reached.val) ∧ (∀ i : Nat, a.promoted.val[i]? ≠ some true) ∧
      ∀ i ∈ a.reached.val, Touched objects.val m i := by
  unfold reach.members at run
  obtain ⟨b, hb, run⟩ := bound run
  obtain ⟨n, hn, run⟩ := bound run
  obtain ⟨w, hw, run⟩ := bound run
  obtain ⟨it, hi, run⟩ := bound run
  obtain ⟨⟨w1, r1⟩, hl, run⟩ := bound run
  obtain ⟨v, hv, run⟩ := bound run
  cases ok_inj run
  have clear : ∀ {n : Std.Usize} {v : alloc.vec.Vec Bool}, alloc.vec.from_elem_global core.clone.CloneBool false n = ok v → ∀ i : Nat,
      v.val[i]? ≠ some true := by
    intro n v h i e
    obtain ⟨_, run, all, _⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false n rfl)
    cases ok_inj (h.symm.trans run)
    have := List.mem_of_getElem? e
    simp_all
  cases ok_inj hi
  unfold reach.members_loop at hl
  suffices Waits objects.val m w1 ∧ (∀ i ∈ pending.val, w1.val[i.val]? = some true ∨ i ∈ r1.val) ∧ ∀ i ∈ r1.val, Touched objects.val m i from
    ⟨this.1, this.2.1, clear hv, this.2.2⟩
  refine PartialLoop.returns (fun x : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Bool × alloc.vec.Vec Std.Usize =>
      x.1.slice.val = pending.val ∧ Waits objects.val m x.2.1 ∧
      (∀ j i, j < x.1.i → pending.val[j]? = some i → x.2.1.val[i.val]? = some true ∨ i ∈ x.2.2.val) ∧ ∀ i ∈ x.2.2.val, Touched objects.val m i)
    (fun y => Waits objects.val m y.1 ∧ (∀ i ∈ pending.val, y.1.val[i.val]? = some true ∨ i ∈ y.2.val) ∧ ∀ i ∈ y.2.val, Touched objects.val m i) ?_
    ⟨rfl, fun i e => (clear hw _ e).elim, fun _ _ lt => (Nat.not_lt_zero _ lt).elim, fun _ h => by simp at h⟩ hl
  rintro ⟨it, w2, r2⟩ x ⟨same, waits, past, live⟩ step
  dsimp only at same waits past live step
  unfold reach.members_loop.body at step
  obtain ⟨⟨o, it1⟩, hn, step⟩ := bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o with
  | none =>
    cases ok_inj step
    refine ⟨waits, fun i mem => ?_, live⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact past j i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
  | some oi =>
    cases next (by simp)
    simp only [uncurry] at step
    obtain ⟨o1, ho, step⟩ := bound step
    have ho := index_ok ho
    obtain ⟨b1, ht, step⟩ := bound step
    split at step
    next yes =>
      obtain ⟨r3, hr, step⟩ := bound step
      have hr := push_ok hr
      cases ok_inj step
      refine ⟨same, waits, fun j i lt hj => ?_, fun i h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact (past j i lt hj).imp id fun h => by rw [hr]; exact List.mem_append_left _ h
      · cases Option.some.inj (hj.symm.trans at_)
        exact .inr (by rw [hr]; simp)
      · rw [hr, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact live i h
        · subst yes
          obtain ⟨si, s, hs, own, h⟩ := touched_live good ht
          exact ⟨(i, si), o1, s, rfl, h, ho, hs, own⟩
    next quiet =>
      have quiet : b1 = false := by simpa using quiet
      subst quiet
      obtain ⟨⟨_, back⟩, hs, step⟩ := bound step
      cases ok_inj step
      obtain ⟨old, put⟩ := vec_set hs
      have set : ∀ i : Std.Usize, (back true).val[i.val]? = some true ↔ i = oi ∨ w2.val[i.val]? = some true := by
        intro i
        rw [put, List.getElem?_set]
        by_cases e : oi = i
        · subst e
          simp [(List.getElem?_eq_some_iff.mp old).1]
        · rw [ite_eq_right fun h => e (UScalar.eq_of_val_eq h)]
          simp [Ne.symm e]
      refine ⟨same, fun i w => ?_, fun j i lt hj => ?_, live⟩
      · rcases (set i).mp w with rfl | w
        · rintro ⟨r, o, s, rfl, h, ho', hs', own⟩
          cases Option.some.inj (ho'.symm.trans ho)
          exact touched_exact good ht _ s hs' own h
        · exact waits i w
      · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact (past j i lt hj).imp (fun h => (set i).mpr (.inr h)) id
        · cases Option.some.inj (hj.symm.trans at_)
          exact .inl ((set _).mpr (.inl rfl))

variable {objects : Slice Object} {res : Ref → Ref} {find : Str → Option Ref} {T K : Type} {inst : core.ops.function.Fn T Ref Ref} {resolve : T}
  {look : core.ops.function.Fn K Str (Option Ref)} {kept : K}

/-- **The ordered walk,** from the marks and the queue that the roots leave. All that is queued is marked, with everything it leads to, and a
pending archive member has its own roots marked too, unless none of its definitions is live. No other file gets anything marked. -/
theorem walk_exact {pending : Slice Std.Usize} (numbered : ∀ o ∈ objects.val, Numbered o)
    (resolves : ∀ r r', inst.call resolve r = ok r' → r' = res r) (finds : ∀ n r, look.call kept n = ok r → r = find n)
    {q q' : Queue} {m m' : Marks} {a b : reach.Members} (inv : Inv objects.val res q.val m) (before : reach.members m objects pending = ok a)
    (run : reach.reach inst look q m a objects resolve kept = ok (.Ok (), q', m', b)) :
    Inv objects.val res [] m' ∧ Le m m' ∧ (∀ r ∈ q.val, held m'.symbols (res r)) ∧ Promoted objects.val res find [] m' b.promoted ∧
      (∀ i ∈ pending.val, b.promoted.val[i.val]? = some true ∨ ¬Touched objects.val m' i) ∧
      ∀ first, Home objects.val first m → Home objects.val first m' := by
  obtain ⟨waits, all, none, live⟩ := members_exact inv.sound.symbols before
  have w := reach_exact numbered resolves finds inv waits (fun i _ h => (none i.val h).elim) live run
  exact ⟨w.inv, w.le, w.queued, w.promoted, fun i mem => w.members i (all i mem), w.home⟩

#print axioms contains_held
#print axioms walk_exact
#print axioms members_exact
end WasmReach
