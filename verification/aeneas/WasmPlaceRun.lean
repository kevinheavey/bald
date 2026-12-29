import WasmPlaceSteps

/-! A run of ordinary segments: its addresses, and the table that they are stored in. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout PartialLoop
open core.iter.traits.iterator
namespace WasmPlace
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- An object and one of its data segments. -/
abbrev Key := Std.Usize × Std.Usize
abbrev Table := List (List (Option Std.U64))
abbrev Objects := Slice (bald_wasm_object.object.Object (σ := σ))

def chunk? (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (k : Key) : Option bald_wasm_object.object.Chunk :=
  (objects.val[k.1.val]?).bind (·.data.val[k.2.val]?)

/-- The exponent of a segment's alignment. -/
def power (c : bald_wasm_object.object.Chunk) : Nat := c.alignment_and_flags.val % 128

theorem alignment_ok (c : bald_wasm_object.object.Chunk) :
    ∃ p, bald_wasm_object.object.Chunk.alignment c = ok p ∧ p.val = power c := by
  refine ⟨core.convert.num.FromU32U8.from (c.alignment_and_flags &&& 127#u8),
    by simp [bald_wasm_object.object.Chunk.alignment, lift], ?_⟩
  have : (core.convert.num.FromU32U8.from (c.alignment_and_flags &&& 127#u8)).val = (c.alignment_and_flags &&& 127#u8 : Std.U8).val := by simp
  rw [this, UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7

def look (t : Table) (k : Key) : Option (Option Std.U64) := (t[k.1.val]?).bind (·[k.2.val]?)

/-- `t'` is `t` with the address `a` for `k`. -/
def Put (t : Table) (k : Key) (a : Nat) (t' : Table) : Prop :=
  (∃ x : Std.U64, look t' k = some (some x) ∧ x.val = a) ∧ ∀ k', k' ≠ k → look t' k' = look t k'

theorem set_put {t : Table} {k : Key} {a : Std.U64} {row : List (Option Std.U64)} (h : t[k.1.val]? = some row) (room : k.2.val < row.length) :
    Put t k a.val (t.set k.1.val (row.set k.2.val (some a))) := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨⟨a, by simp [look, List.getElem?_set, lt, room], rfl⟩, fun k' ne => ?_⟩
  unfold look
  rw [List.getElem?_set]
  by_cases one : k.1.val = k'.1.val
  · have two : k.2.val ≠ k'.2.val := fun two => ne (Prod.ext (UScalar.eq_of_val_eq one.symm) (UScalar.eq_of_val_eq two.symm))
    rw [← one, ite_eq_left rfl, ite_eq_left lt, h, Option.bind_some, Option.bind_some, List.getElem?_set, ite_eq_right two]
  · rw [ite_eq_right one]

/-- Two borrows, of a row and of its entry, end with the entry replaced. -/
theorem put_ok {t : Table} {k : Key} {a : Std.U64} {s s1 : Slice (Option Std.U64)} {back}
    (one : bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut t k.1 = ok (s, back))
    (two : Slice.update s k.2 (some a) = ok s1) : Put t k a.val (back s1) := by
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut at one
  split at one
  next row h =>
    split at one
    next small =>
      have := (by simpa using one : (Slice.from row small, _) = (s, back))
      cases this
      unfold Slice.update at two
      split at two
      · simp at two
      next old here =>
        have lt : k.2.val < row.length := by
          have := (List.getElem?_eq_some_iff.mp here).1
          simpa using this
        have := (by simpa using two : _ = s1)
        subst this
        simpa using set_put (a := a) h lt
    · simp at one
  · simp at one

/-- `t'` is `t` with an address for each key. -/
inductive Puts : Table → List Key → List Nat → Table → Prop
  | nil {t} : Puts t [] [] t
  | cons {t k a t1 ks xs t2} : Put t k a t1 → Puts t1 ks xs t2 → Puts t (k :: ks) (a :: xs) t2

theorem Puts.other {t ks xs t'} (h : Puts t ks xs t') {k} (out : k ∉ ks) : look t' k = look t k := by
  induction h with
  | nil => rfl
  | cons put _ ih =>
    simp only [List.mem_cons, not_or] at out
    rw [ih out.2, put.2 _ out.1]

/-- With no key twice, each address stays. -/
theorem Puts.holds {t ks xs t'} (h : Puts t ks xs t') (once : ks.Nodup) : ∀ {i : Nat} {k a}, ks[i]? = some k → xs[i]? = some a →
    ∃ x : Std.U64, look t' k = some (some x) ∧ x.val = a := by
  induction h with
  | nil => intro i k a h; simp at h
  | @cons t k a t1 ks xs t2 put rest ih =>
    obtain ⟨out, once⟩ := List.nodup_cons.mp once
    intro i k' a' hk ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk ha
      subst hk ha
      rw [rest.other out]
      exact put.1
    | succ i => exact ih once (by simpa using hk) (by simpa using ha)

theorem run_loop_ok (it : core.slice.iter.Iter Key) (v : alloc.vec.Vec Std.U64) (t : Table) (same : v.val.length = (it.slice.val.drop it.i).length) :
    Gives (place.run_loop ⟨it, v⟩ t) fun t' => Puts t (it.slice.val.drop it.i) (vals v) t' := by
  unfold place.run_loop
  refine Gives.loops (inv := fun x => x.1.snd.val.length = (x.1.fst.slice.val.drop x.1.fst.i).length ∧
    ∀ t', Puts x.2 (x.1.fst.slice.val.drop x.1.fst.i) (vals x.1.snd) t' → Puts t (it.slice.val.drop it.i) (vals v) t') ?_
    ⟨same, fun _ h => h⟩
  rintro ⟨⟨it, v⟩, t1⟩ ⟨same, later⟩
  simp only at same later
  unfold place.run_loop.body
  refine Gives.step fun ⟨o, z⟩ next => ?_
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at next
  obtain ⟨⟨oa, it'⟩, na, next⟩ := bound next
  obtain ⟨slice, ends, more⟩ := next_element _ na
  cases oa with
  | none =>
    have := (by simpa using next : _ ∧ _)
    obtain ⟨rfl, rfl⟩ := this
    have over : it.slice.val.drop it.i = [] := List.drop_eq_nil_of_le (ends rfl).1
    have empty : v.val = [] := List.eq_nil_of_length_eq_zero (by rw [same, over]; rfl)
    exact Gives.ret (later _ (by simp only [over, vals, empty, List.map_nil]; exact .nil))
  | some k =>
    obtain ⟨here, moved⟩ := more _ rfl
    have split_ : it.slice.val.drop it.i = k :: it'.slice.val.drop it'.i := by
      rw [moved, slice]
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp here
      rw [← eq, List.drop_eq_getElem_cons lt]
    obtain ⟨⟨ob, v'⟩, nb, next⟩ := bound next
    change alloc.vec.into_iter.IteratorIntoIter.next v = _ at nb
    unfold alloc.vec.into_iter.IteratorIntoIter.next at nb
    split at nb
    next empty =>
      rw [split_, show v.val = [] from empty] at same
      simp at same
    next a rest full =>
      have full : v.val = a :: rest := full
      simp only [ok.injEq] at nb
      cases nb
      have next : (ok (some (k, a), ⟨it', alloc.vec.Vec.from rest (by have := v.property; rw [full] at this; simp at this; omega)⟩) :
        Result (Option (Key × Std.U64) × core.iter.adapters.zip.Zip (core.slice.iter.Iter Key) (alloc.vec.into_iter.IntoIter Std.U64))) = ok (o, z) := next
      simp only [ok.injEq] at next
      cases next
      rw [split_, full] at same
      refine Gives.step fun ⟨s, back⟩ one => Gives.step fun s1 two => Gives.ret ⟨by simpa using same, fun t' puts => later t' ?_⟩
      simp only [split_, vals, full, List.map_cons]
      exact .cons (put_ok one two) (by simpa [vals] using puts)

theorem Run.length {n rest xs e} (h : Run n rest xs e) : rest.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- What is known of the input: a key names a segment, and its alignment was checked when the object was read. -/
def Known (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (ks : List Key) : Prop :=
  ∀ k ∈ ks, ∃ c, chunk? objects k = some c ∧ power c < 64

def align (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (k : Key) : Nat := ((chunk? objects k).map power).getD 0
def size (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (k : Key) : Nat := ((chunk? objects k).map (·.bytes.val.length)).getD 0

theorem got_slice {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  have : s[i]? = some x := by simpa using h
  rw [this]

theorem got_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  have : v[i.val]? = some x := by simpa using h
  rw [this]

theorem one_shift (p : Std.U32) (h : p.val < 64) :
    ∃ z : Std.U64, (1#u64 <<< p : Result Std.U64) = ok z ∧ Std.U64.wrapping_shl 1#u64 p = z ∧ z.val = 2^p.val := by
  have value : (⟨(1#u64).bv <<< p.val⟩ : Std.U64).val = 2^p.val := by
    have := Nat.pow_lt_pow_right (a := 2) (by omega) h
    show (1#64 <<< p.val).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simpa using this
  exact ⟨_, Straight.shlBy 1#u64 p h, Straight.shlU64By 1#u64 p h, value⟩

theorem cast_size {n : Std.Usize} {k : Nat} (h : n.val = k ∧ k ≤ Std.Usize.max) : (UScalar.cast .U64 n).val = k := by
  rw [UScalar.cast_val_eq, h.1]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 ?_)
  rcases System.Platform.numBits_eq with e | e <;> simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, e]

omit [Calls σ] in
theorem shape_call {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {k : Key} {c} (h : chunk? objects k = some c) (small : power c < 64) :
    ∃ x : Std.U64 × Std.U64, place.run.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizePairU64U64.call_mut objects k = ok (x, objects) ∧
      x.1.val = 2^align objects k ∧ x.2.val = size objects k := by
  obtain ⟨oi, di⟩ := k
  obtain ⟨o, ho, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, same⟩ := alignment_ok c
  obtain ⟨z, one, two, value⟩ := one_shift p (by omega)
  refine ⟨(z, UScalar.cast .U64 (Slice.len c.bytes)), ?_, by simp only [align, h, Option.map_some, Option.getD_some, value, same], ?_⟩
  · unfold place.run.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizePairU64U64.call_mut
    have ho : objects.index_usize oi = ok o := got_slice ho
    have hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) o.data di = ok c := got_vec hc
    change (do
      let o ← objects.index_usize oi
      let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) o.data di
      let i ← bald_wasm_object.object.Chunk.alignment c1
      let ba ← AlignmentPower.bytes i
      let i2 ← lift (UScalar.cast .U64 (Slice.len c1.bytes))
      ok ((ba, i2), objects)) = _
    refine (Straight.pass ho _).trans ((Straight.pass hc _).trans ((Straight.pass hp _).trans ?_))
    exact (Straight.pass (x := z) (by simp [AlignmentPower.bytes, one, two, lift]) _).trans
      ((Straight.pass (x := UScalar.cast .U64 (Slice.len c.bytes)) (by simp [lift]) _).trans rfl)
  · simp only [size, h, Option.map_some, Option.getD_some]
    have := c.bytes.property
    rw [UScalar.cast_val_eq]
    simp only [Slice.len_val]
    refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this ?_)
    rcases System.Platform.numBits_eq with e | e <;> simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, e]

/-- **`run`.** Each segment gets the least aligned address after the one before it, and no other entry changes. -/
theorem run_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {segment : Slice Key} (known : Known objects segment.val)
    (start : Std.U64) (t : Table) :
    Gives (place.run objects segment none start t) fun r => ∀ e, r.1 = .Ok e →
      ∃ xs, Run start.val (segment.val.map fun k => (2^align objects k, size objects k)) xs e.val ∧ Puts t segment.val xs r.2 := by
  classical
  let f : Key → Std.U64 × Std.U64 := fun k => if h : ∃ c, chunk? objects k = some c ∧ power c < 64 then
    (shape_call h.choose_spec.1 h.choose_spec.2).choose else default
  have calls : ∀ k ∈ segment.val, place.run.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizePairU64U64.call_mut objects k = ok (f k, objects) ∧
      (f k).1.val = 2^align objects k ∧ (f k).2.val = size objects k := fun k mem => by
    have h := known k mem
    simp only [f, h, _root_.dite_true]
    exact (shape_call h.choose_spec.1 h.choose_spec.2).choose_spec
  unfold place.run
  refine Gives.step fun i hi => Gives.step fun m hm => Gives.step fun shape hs => ?_
  have hi : i = ⟨segment, 0⟩ := by simpa [core.slice.Slice.iter, eq_comm] using hi
  subst hi
  have hm : m = ⟨⟨segment, 0⟩, objects⟩ := by simpa [core.iter.traits.iterator.Iterator.map.default, eq_comm] using hm
  subst hm
  have trace := (Iterator.Yields.ofSlice segment 0).map
    place.run.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizePairU64U64 objects f (fun k mem => (calls k (by simpa using mem)).1)
  obtain ⟨v, hv, values⟩ := trace.collect (by simp)
  have : v = shape := by simpa using hv.symm.trans hs
  subst this
  simp only [lift, bind_ok]
  refine Gives.step fun r placed => ?_
  have good := sequence_ok _ _ _ _ placed
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact Gives.step fun _ back => Gives.ret fun e same => by simp at back; rw [← back] at same; cases same
  | Ok val =>
    obtain ⟨e, addresses⟩ := val
    have good := good e addresses rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine Gives.step fun z hz => Gives.step fun t' stored => Gives.ret fun e' same => ?_
    cases same
    have shape_ : rows v.val = segment.val.map fun k => (2^align objects k, size objects k) := by
      rw [values, rows, List.map_map]
      refine List.map_congr_left fun k mem => ?_
      have mem : k ∈ segment.val := by simpa using mem
      exact Prod.ext (calls k mem).2.1 (calls k mem).2.2
    have good : Run start.val (rows v.val) (vals addresses) e.val := by simpa [alloc.vec.Vec.deref] using good
    rw [shape_] at good
    have zipped : z = ⟨⟨segment, 0⟩, addresses⟩ := by
      unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at hz
      obtain ⟨b, hb, hz⟩ := bound hz
      have hb : addresses = b := ok_inj hb
      subst hb
      simpa [eq_comm] using hz
    subst zipped
    have length := good.length
    refine ⟨vals addresses, good, ?_⟩
    simpa using run_loop_ok ⟨segment, 0⟩ addresses t (by simpa [vals] using length.symm) _ stored

#print axioms run_ok
end WasmPlace
