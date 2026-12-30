import MergeStringParts
import CollectRuns

/-! `merge`: every string of every input is in the merged bytes, at the offset that is recorded for its place in the input. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_strings
namespace MergeStrings
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun CollectRuns

/-- What `lay_out` does, which the translation of `string-tail` shows. -/
def LaysOut : Prop := ∀ par (names : Slice (Slice Std.U8)) (bytes : alloc.vec.Vec Std.U8) (offsets : alloc.vec.Vec Std.U64),
  bald_string_tail.lay_out par names 0#usize = ok (bytes, offsets) →
  (∀ (i : Nat) (n : Slice Std.U8), names.val[i]? = some n → ∃ o : Std.U64, offsets.val[i]? = some o ∧
    (bytes.val.drop o.val).take (n.val.length+1) = n.val ++ [0#u8]) ∧
  ∃ ns, (∀ n ∈ ns, ∃ s ∈ names.val, s.val = n) ∧ bytes.val = joined ns

/-- The bytes at `o` are this string and a zero. -/
def Holds (bytes : List Std.U8) (o : Nat) (t : Text) : Prop := (bytes.drop o).take (t.length+1) = t ++ [0#u8]

/-! ### One batch -/

/-- With the first number of its shard, `id` leads to the place of `t`. -/
def Good (bytes : List Std.U8) (placed : List Std.U64) (first : List Std.Usize) (s : Nat) (id : Std.U32) (t : Text) : Prop :=
  ∃ a o, first[s]? = some a ∧ placed[a.val+id.val]? = some o ∧ Holds bytes o.val t

/-- The next row, and what a change to it does. -/
theorem stepped {T : Type} {it it' : core.slice.iter.IterMut T} {o : Option T} {back} (h : core.slice.iter.IteratorIterMut.next it = ok (o, it', back)) :
    (∀ x rest, it.slice.val.drop it.i = x :: rest → o = some x ∧ it'.slice = it.slice ∧ it'.i = it.i+1 ∧ it.slice.val.drop (it.i+1) = rest ∧
      ∀ z y, it.i < z.slice.val.length → (back z (some y)).slice.val.length = z.slice.val.length ∧
        (back z (some y)).slice.val.drop it.i = y :: z.slice.val.drop (it.i+1)) ∧
    (it.slice.val.drop it.i = [] → o = none ∧ it' = it ∧ back it' none = it) := by
  unfold core.slice.iter.IteratorIterMut.next at h
  split at h
  · next lt =>
    have lt' : it.i < it.slice.val.length := by simpa using lt
    cases same h
    refine ⟨fun x rest is => ?_, fun no => absurd (List.drop_eq_nil_iff.mp no) (by omega)⟩
    rw [List.drop_eq_getElem_cons lt'] at is
    cases is
    refine ⟨rfl, rfl, rfl, rfl, fun z y inside => ?_⟩
    have put : (z.slice.setAtNat it.i y).val = z.slice.val.set it.i y := by simp [Slice.setAtNat]
    refine ⟨by rw [put, List.length_set], ?_⟩
    rw [put, List.drop_eq_getElem_cons (by simpa using inside), List.getElem_set_self, List.drop_set_of_lt (by omega)]
  · next no =>
    have no' : it.slice.val.length ≤ it.i := by simpa using no
    cases same h
    exact ⟨fun x rest is => absurd is (by rw [List.drop_eq_nil_of_le no']; simp), fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The rows from `iter.i` on still have their shards. Those before it are `done_`. -/
theorem offsets_loop {bytes : List Std.U8} {placed : alloc.vec.Vec Std.U64} {first : alloc.vec.Vec Std.Usize} :
    ∀ (rows : List (Std.U64 × Std.U64)) (ts : List Text) {iter out : core.slice.iter.IterMut (Std.U64 × Std.U64)}
      {back : core.slice.iter.IterMut (Std.U64 × Std.U64) → core.slice.iter.IterMut (Std.U64 × Std.U64)} {done_ : List (Std.U64 × Std.U64)}
      {next : alloc.vec.Vec (core.slice.iter.Iter Std.U32)}, iter.slice.val.drop iter.i = rows → rows.length = ts.length → (∀ x ∈ rows, x.2.val ≤ Std.Usize.max) →
      (∀ z, z.slice.val.length = iter.slice.val.length → (back z).slice.val = done_ ++ z.slice.val.drop iter.i) →
      (∀ (s : Nat) i, next.val[s]? = some i → ∃ ids, (core.iter.traits.iterator.IteratorSliceIter _).Yields i ids ∧
        List.Forall₂ (Good bytes placed.val first.val s) ids (select s (rows.map (·.2.val)) ts)) →
      merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call_loop placed first iter back next = ok out →
      ∃ new, out.slice.val = done_ ++ new ∧ new.map (·.1) = rows.map (·.1) ∧ List.Forall₂ (fun x t => Holds bytes (x : Std.U64 × Std.U64).2.val t) new ts := by
  intro rows
  induction rows with
  | nil =>
    intro ts iter out back done_ next is len small grows good run
    cases List.eq_nil_of_length_eq_zero len.symm
    unfold merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call_loop at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call_loop.body at hx
    unbind hx with ⟨o, it, put⟩, h1
    simp only [uncurry_apply_pair] at hx
    obtain ⟨rfl, rfl, kept⟩ := (stepped h1).2 is
    cases same hx
    cases same run
    exact ⟨[], by rw [kept, grows _ rfl, is], rfl, .nil⟩
  | cons row rows ih =>
    intro ts iter out back done_ next is len small grows good run
    cases ts with
    | nil => cases len
    | cons t ts =>
    unfold merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call_loop at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call_loop.body at hx
    unbind hx with ⟨o, it, put⟩, h1
    simp only [uncurry_apply_pair] at hx
    obtain ⟨rfl, slice_, i_, tail, put_⟩ := (stepped h1).1 _ _ is
    have inside : iter.i < iter.slice.val.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at is; cases is
    obtain ⟨start, shard⟩ := row
    simp only [uncurry_apply_pair] at hx
    unbind hx with shard1, h2
    unbind hx with ⟨i, back1⟩, h3
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨o1, i1⟩, h4
    simp only [uncurry_apply_pair] at hx
    unbind hx with id, h5
    unbind hx with i2, h6
    unbind hx with i3, h7
    unbind hx with i4, h8
    unbind hx with i5, h9
    cases same hx
    have shard_ : shard1.val = shard.val := by
      have := small _ (.head _)
      rw [lifted h2, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      dsimp only at this
      rw [Std.Usize.max_def] at this
      have := Nat.two_pow_pos System.Platform.numBits
      simp only [UScalarTy.numBits, Std.Usize.numBits] at *
      omega
    obtain ⟨old, back_⟩ := lent h3
    rw [shard_] at old back_
    obtain ⟨ids, yields, named⟩ := good shard.val i old
    rw [List.map_cons, select_cons, ite_eq_left rfl] at named
    cases expected h5
    cases named with
    | @cons id' _ ids _ first_ named =>
    cases yields with | cons step yields =>
    cases same (step.symm.trans h4)
    obtain ⟨a, o, at1, at2, holds⟩ := first_
    cases (shard_ ▸ index_at h6 : first.val[shard.val]? = some i2).symm.trans at1
    have i3_ : i3.val = id.val := by rw [lifted h7]; scalar_tac
    have cap := placed.property
    have lt := (List.getElem?_eq_some_iff.mp at2).1
    have i4_ := plus (by first | exact .inl h8 | exact .inr h8) (by omega)
    have found := index_at h9
    rw [i4_, i3_] at found
    cases found.symm.trans at2
    obtain ⟨new, grown, starts_, all⟩ := ih ts (done_ := done_ ++ [(start, i5)]) (by rw [slice_, i_]; exact tail) (by simpa using len) (fun x mem => small x (.tail _ mem)) (fun z size => by
      rw [slice_] at size
      obtain ⟨long, now⟩ := put_ z (start, i5) (by omega)
      rw [grows _ (by rw [long, size]), now, i_]; simp) (fun s j at_ => by
      rw [back_] at at_
      by_cases e : shard.val = s
      · subst e
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1] at at_
        cases at_
        exact ⟨ids, yields, named⟩
      · rw [List.getElem?_set_ne e] at at_
        obtain ⟨ids', y, n⟩ := good s j at_
        rw [List.map_cons, select_cons, ite_eq_right e] at n
        exact ⟨ids', y, n⟩) run
    exact ⟨(start, i5) :: new, by rw [grown]; simp, by simp [starts_], .cons holds all⟩

abbrev Table := alloc.vec.Vec (Slice Std.U8) × alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- What is known about a batch: its strings in order, and the shard of each. -/
structure Found (batch : merge.Batch) (shards : Nat) (f : merge.Found) (ts : List Text) : Prop where
  split : Split batch.bytes.val ts
  first : f.strings.val.map (·.1.val) = starts batch.start.val ts
  small : ∀ x ∈ f.strings.val, x.2.val < shards
  length : f.shards.val.length = shards
  each : ∀ (s : Nat) (r : alloc.vec.Vec (Std.U64 × Slice Std.U8)), f.shards.val[s]? = some r → texts r = select s (f.strings.val.map (·.2.val)) ts

theorem starts_length (a : Nat) (ts : List Text) : (starts a ts).length = ts.length := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simp [starts, ih]

theorem part_ok {bytes : List Std.U8} {tables : alloc.vec.Vec Table} {placed : alloc.vec.Vec Std.U64} {first : alloc.vec.Vec Std.Usize}
    {b : Std.Usize} {f : merge.Found} {batch : merge.Batch} {ts : List Text} (found : Found batch tables.val.length f ts)
    (good : ∀ (s : Nat) (t : Table), tables.val[s]? = some t → ∃ row r, t.2.val[b.val]? = some row ∧ f.shards.val[s]? = some r ∧
      List.Forall₂ (Good bytes placed.val first.val s) row.val (texts r)) {out : alloc.vec.Vec (Std.U64 × Std.U64)}
    (run : merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call (tables, placed, first) (b, f) = ok out) :
    out.val.map (·.1.val) = starts batch.start.val ts ∧ List.Forall₂ (fun x t => Holds bytes (x : Std.U64 × Std.U64).2.val t) out.val ts := by
  unfold merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64.call at run
  unbind run with it, h1
  unbind run with m, h2
  unbind run with next, h3
  unbind run with ⟨iter, whole⟩, h4
  simp only [uncurry_apply_pair] at run
  unbind run with filled, h5'
  rename' run => run', h5' => run
  change (ok _ : Result _) = _ at h1
  cases same h1
  change (ok _ : Result _) = _ at h2
  cases same h2
  change (ok _ : Result _) = _ at h4
  cases same h4
  have call : ∀ (t : Table) i b', merge.merge.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairVecShared9SliceU8VecVecU32Iter10U32.call_mut b t = ok (i, b') →
      b' = b ∧ ∃ row, t.2.val[b.val]? = some row ∧ (core.iter.traits.iterator.IteratorSliceIter _).Yields i row.val := by
    intro t i b' h
    unfold merge.merge.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairVecShared9SliceU8VecVecU32Iter10U32.call_mut at h
    unbind h with v, h5
    unbind h with j, h6
    change (ok _ : Result _) = _ at h6
    cases same h6
    cases same h
    refine ⟨rfl, v, index_at h5, ?_⟩
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref v) 0
    rwa [List.drop_zero, show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val _ _] at this
  have yields : (core.iter.traits.iterator.IteratorSliceIter Table).Yields ⟨alloc.vec.Vec.deref tables, 0⟩ tables.val := by
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref tables) 0
    rwa [List.drop_zero, show (alloc.vec.Vec.deref tables).val = tables.val from Slice.from_val _ _] at this
  have all := collected (fn := merge.merge.closure_3.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairVecShared9SliceU8VecVecU32Iter10U32)
    (fun t i b' h => (call t i b' h).1) yields h3
  have count : f.strings.val.length = ts.length := by
    have := congrArg List.length found.first
    simpa [starts_length] using this
  obtain ⟨new, a, c, d⟩ := offsets_loop (bytes := bytes) (done_ := []) f.strings.val ts (iter := ⟨f.strings.slice, 0⟩) (back := fun im => im) rfl count
    (fun x mem => Nat.le_trans (Nat.le_of_lt (found.small x mem)) tables.property) (fun _ _ => rfl) (fun s i at_ => by
    have lt : s < next.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have lt' : s < tables.val.length := by rw [all.length_eq]; exact lt
    have called := (List.forall₂_iff_get.mp all).2 s lt' lt
    simp only [List.get_eq_getElem] at called
    rw [show next.val[s] = i from (List.getElem?_eq_some_iff.mp at_).2] at called
    obtain ⟨-, row, one, y⟩ := call _ _ _ called
    obtain ⟨row', r, two, three, names⟩ := good s _ (List.getElem?_eq_getElem lt')
    cases one.symm.trans two
    exact ⟨row.val, y, found.each s r three ▸ names⟩) run
  have a : out.val = new := by rw [← same run']; exact a
  rw [a]
  refine ⟨?_, d⟩
  rw [← found.first]
  have := congrArg (List.map UScalar.val) c
  simpa [Function.comp_def] using this

/-! ### Cutting the inputs -/

theorem widened (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with w | w <;> simp [w] at this ⊢ <;> omega

/-- These batches follow each other from `a` to the end of an input. -/
def Cuts (input : List Std.U8) : Nat → List merge.Batch → Prop
  | a, [] => input.length ≤ a
  | a, b :: bs => b.start.val = a ∧ input.drop a = b.bytes.val ++ input.drop (a+b.bytes.val.length) ∧ a+b.bytes.val.length ≤ input.length ∧
      Cuts input (a+b.bytes.val.length) bs

theorem cut_ok {input : Slice Std.U8} (n : Nat) : ∀ {batches batches' : alloc.vec.Vec merge.Batch} {at_ : Std.Usize}, input.val.length-at_.val = n →
    merge.merge_loop0_loop0 batches input at_ = ok batches' → ∃ new, batches'.val = batches.val ++ new ∧ Cuts input.val at_.val new := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro batches batches' at_ size run
  unfold merge.merge_loop0_loop0 at run
  rw [unroll] at run
  unbind run with x, hx
  unfold merge.merge_loop0_loop0.body at hx
  dsimp only at hx
  split at hx
  rotate_left
  · next more =>
    cases same hx
    cases same run
    exact ⟨[], by simp, by show input.val.length ≤ at_.val; scalar_tac⟩
  next more =>
  have more : at_.val < input.val.length := by scalar_tac
  unbind hx with i2, h1
  unbind hx with i3, h2
  unbind hx with i4, h3
  unbind hx with least, h4
  unbind hx with i5, h5
  unbind hx with s, h6
  unbind hx with o, h7
  unbind hx with i6, h8
  unbind hx with end_, h9
  unbind hx with i7, h10
  unbind hx with s1, h11
  unbind hx with batches1, h12
  cases same hx
  change core.slice.index.SliceIndexRangeUsizeSlice.index _ _ = _ at h11
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at h11
  split at h11
  rotate_left
  · simp at h11
  next bounds =>
  have bounds : at_.val ≤ end_.val ∧ end_.val ≤ input.val.length := by simpa using bounds
  have s1_ : s1.val = (input.val.drop at_.val).take (end_.val-at_.val) := by rw [← same h11]; simp [List.slice]
  have long : s1.val.length = end_.val-at_.val := by rw [s1_, List.length_take, List.length_drop]; omega
  have ahead : at_.val < end_.val := by
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have len_ : (Slice.len input).val = input.val.length := rfl
    have cap := input.property
    have i2_ := minus (by first | exact .inl h1 | exact .inr h1) (by omega)
    have i3_ : i3.val = 2^18 := by
      obtain ⟨m, run, is⟩ := Straight.sizeOne 18#i32 (by decide)
      unfold merge.BATCH at h2
      rw [run] at h2
      rw [← same h2, is]
      rfl
    have i4_ : i4.val = min i3.val i2.val := by rw [lifted h3]; exact core.cmp.impls.OrdUsize.min_val _ _
    have least_ := plus (by first | exact .inl h4 | exact .inr h4) (by omega)
    have i5_ := minus (by first | exact .inl h5 | exact .inr h5) (by omega)
    have s_ := from_ok h6
    obtain ⟨lt, -, -⟩ := nul_ok h7 (expected h8)
    rw [s_, List.length_drop] at lt
    have := plus (by first | exact .inl h9 | exact .inr h9) (by omega)
    omega
  obtain ⟨new, grown, cuts⟩ := ih (input.val.length-end_.val) (by omega) rfl run
  refine ⟨⟨i7, s1⟩ :: new, by rw [grown, pushed h12]; simp, ?_, ?_, ?_, ?_⟩
  · rw [lifted h10]; exact widened at_
  · show _ = s1.val ++ _
    rw [long, show at_.val+(end_.val-at_.val) = end_.val by omega, s1_]
    conv_lhs => rw [← List.take_append_drop (end_.val-at_.val) (input.val.drop at_.val), List.drop_drop, show at_.val+(end_.val-at_.val) = end_.val by omega]
  · show at_.val+s1.val.length ≤ _; omega
  · show Cuts _ (at_.val+s1.val.length) _
    rw [long, show at_.val+(end_.val-at_.val) = end_.val by omega]; exact cuts

/-- The number of batches up to the end of each input. -/
def ends (a : Nat) : List (List merge.Batch) → List Nat
  | [] => []
  | g :: gs => (a+g.length) :: ends (a+g.length) gs

theorem cuts_ok : ∀ (inputs : List (Slice Std.U8)) {iter : core.slice.iter.Iter (Slice Std.U8)} {batches batches' : alloc.vec.Vec merge.Batch}
    {es es' : alloc.vec.Vec Std.Usize}, (core.iter.traits.iterator.IteratorSliceIter _).Yields iter inputs →
    merge.merge_loop0 iter batches es = ok (batches', es') →
    ∃ groups : List (List merge.Batch), batches'.val = batches.val ++ groups.flatten ∧ es'.val.map (·.val) = es.val.map (·.val) ++ ends batches.val.length groups ∧
      List.Forall₂ (fun (i : Slice Std.U8) g => Cuts i.val 0 g) inputs groups := by
  intro inputs
  induction inputs with
  | nil =>
    intro iter batches batches' es es' yields run
    cases yields with | nil stop =>
    unfold merge.merge_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop0.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨[], by simp, by simp [ends], .nil⟩
  | cons input inputs ih =>
    intro iter batches batches' es es' yields run
    cases yields with | cons next_ yields =>
    unfold merge.merge_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop0.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    unbind hx with batches1, h1
    unbind hx with es1, h2
    cases same hx
    obtain ⟨g, grown, cuts⟩ := cut_ok _ rfl h1
    obtain ⟨gs, a, b, c⟩ := ih yields run
    have size : batches1.val.length = batches.val.length+g.length := by rw [grown, List.length_append]
    refine ⟨g :: gs, by rw [a, grown]; simp, ?_, .cons cuts c⟩
    rw [b, pushed h2, List.map_append, List.append_assoc, ends, size]
    congr 1
    show [batches1.val.length] ++ _ = _
    rw [size]; rfl

/-! ### All distinct strings -/

theorem extend_ok {T J : Type} {it : core.iter.traits.iterator.Iterator J T} {xs : List T} {i : J} (yields : it.Yields i xs) :
    ∀ {v w : alloc.vec.Vec T}, loop (alloc.vec.Vec.extendStep it) (v, i) = ok w → w.val = v.val ++ xs := by
  induction yields with
  | nil stop =>
    intro v w run
    rw [unroll] at run
    unfold alloc.vec.Vec.extendStep at run
    dsimp only at run
    rw [stop, bind_ok] at run
    simp only [uncurry_apply_pair, bind_tc_ok] at run
    rw [← same run]; simp
  | cons next_ _ ih =>
    intro v w run
    rw [unroll] at run
    unbind run with x, hx
    unfold alloc.vec.Vec.extendStep at hx
    dsimp only at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    unbind hx with u, h1
    cases same hx
    rw [ih run, pushed h1]; simp

/-- The first number of each shard, and the strings of all. -/
theorem firsts_ok : ∀ (tables : List Table) {iter : core.slice.iter.Iter Table} {first first' : alloc.vec.Vec Std.Usize}
    {strings strings' : alloc.vec.Vec (Slice Std.U8)}, (core.iter.traits.iterator.IteratorSliceIter _).Yields iter tables →
    merge.merge_loop1 iter first strings = ok (first', strings') →
    ∃ new more, first'.val = first.val ++ new ∧ strings'.val = strings.val ++ more ∧ new.length = tables.length ∧
      (∀ (s : Nat) (t : Table), tables[s]? = some t → ∃ a, new[s]? = some a ∧
        ∀ (i : Nat) x, t.1.val[i]? = some x → strings'.val[a.val+i]? = some x) ∧ ∀ x ∈ more, ∃ t ∈ tables, x ∈ t.1.val := by
  intro tables
  induction tables with
  | nil =>
    intro iter first first' strings strings' yields run
    cases yields with | nil stop =>
    unfold merge.merge_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop1.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨[], [], by simp, by simp, rfl, by simp, by simp⟩
  | cons t tables ih =>
    intro iter first first' strings strings' yields run
    cases yields with | cons next_ yields =>
    unfold merge.merge_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop1.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at hx
    obtain ⟨uniq, ids⟩ := t
    simp only [uncurry_apply_pair] at hx
    unbind hx with first1, h1
    unbind hx with strings1, h2
    cases same hx
    have more1 : strings1.val = strings.val ++ uniq.val := by
      unfold alloc.vec.Vec.extendShared alloc.vec.Vec.extend at h2
      unbind h2 with i, h3
      change (ok _ : Result _) = _ at h3
      cases same h3
      have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref uniq) 0
      rw [List.drop_zero, show (alloc.vec.Vec.deref uniq).val = uniq.val from Slice.from_val _ _] at this
      exact extend_ok this h2
    obtain ⟨new, more, a, b, c, d, own⟩ := ih yields run
    refine ⟨alloc.vec.Vec.len strings :: new, uniq.val ++ more, by rw [a, pushed h1]; simp, by rw [b, more1]; simp, by simp [c], fun s t at_ => ?_, fun x mem => ?_⟩
    rotate_left
    · rcases List.mem_append.mp mem with mem | mem
      · exact ⟨_, List.mem_cons_self, mem⟩
      · obtain ⟨t, tm, xm⟩ := own x mem
        exact ⟨t, List.mem_cons_of_mem _ tm, xm⟩
    cases s with
    | zero =>
      cases at_
      refine ⟨_, rfl, fun i x one => ?_⟩
      show strings'.val[strings.val.length+i]? = _
      have lt := (List.getElem?_eq_some_iff.mp one).1
      rw [b, more1, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left lt]; exact one
    | succ s => exact d s t (by simpa using at_)

/-! ### The parts of each input -/

abbrev Part := alloc.vec.Vec (Std.U64 × Std.U64)

theorem taken_ok {n : Nat} : ∀ {i hi : Std.Usize} {parts parts' : alloc.vec.into_iter.IntoIter Part} {all all' : Part}, hi.val-i.val = n →
    merge.merge_loop2_loop0 ⟨i, hi⟩ parts all = ok (parts', all') →
    n ≤ (alloc.vec.Vec.val parts).length ∧ alloc.vec.Vec.val parts' = (alloc.vec.Vec.val parts).drop n ∧
      all'.val = all.val ++ (((alloc.vec.Vec.val parts).take n).map (·.val)).flatten := by
  induction n with
  | zero =>
    intro i hi parts parts' all all' size run
    unfold merge.merge_loop2_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop2_loop0.body at hx
    unbind hx with ⟨o, it⟩, h1
    simp only [uncurry_apply_pair] at hx
    rcases range_step h1 with ⟨lt, -⟩ | ⟨le, rfl⟩
    · omega
    cases same hx
    cases same run
    exact ⟨Nat.zero_le _, rfl, by simp⟩
  | succ n ih =>
    intro i hi parts parts' all all' size run
    unfold merge.merge_loop2_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop2_loop0.body at hx
    unbind hx with ⟨o, it⟩, h1
    simp only [uncurry_apply_pair] at hx
    rcases range_step h1 with ⟨lt, rfl, j, rfl, up⟩ | ⟨le, -⟩
    rotate_left
    · omega
    dsimp only at hx
    unbind hx with ⟨o1, parts1⟩, h2
    simp only [uncurry_apply_pair] at hx
    unbind hx with v, h3
    unbind hx with all1, h4
    cases same hx
    cases expected h3
    have head : alloc.vec.Vec.val parts = v :: alloc.vec.Vec.val parts1 := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h2
      split at h2
      · cases same h2
      · next e => cases same h2; exact e.trans (congrArg (v :: ·) (alloc.vec.Vec.from_val _ _).symm)
    have grown : all1.val = all.val ++ v.val := by
      unfold alloc.vec.Vec.extend at h4
      unbind h4 with i, h5
      change (ok _ : Result _) = _ at h5
      cases same h5
      exact extend_ok (.ofVec v) h4
    obtain ⟨a, b, c⟩ := ih (by omega) run
    rw [head]
    exact ⟨by simpa using a, by rw [b]; rfl, by rw [c, grown]; simp⟩

theorem regroup_ok : ∀ (gs : List (List merge.Batch)) {es : List Std.Usize} {iter : alloc.vec.into_iter.IntoIter Std.Usize} {parts : alloc.vec.into_iter.IntoIter Part}
    {offs offs' : alloc.vec.Vec Part} {start : Std.Usize}, alloc.vec.Vec.val iter = es → es.map (·.val) = ends start.val gs →
    merge.merge_loop2 iter parts offs start = ok offs' →
    ∃ new : List Part, offs'.val = offs.val ++ new ∧ ∃ ps : List (List Part), alloc.vec.Vec.val parts = ps.flatten ++ (alloc.vec.Vec.val parts).drop gs.flatten.length ∧
      List.Forall₂ (fun p (g : List merge.Batch) => p.length = g.length) ps gs ∧ List.Forall₂ (fun (n : Part) p => n.val = (p.map (·.val)).flatten) new ps := by
  intro gs
  induction gs with
  | nil =>
    intro es iter parts offs offs' start is sizes run
    cases List.map_eq_nil_iff.mp sizes
    unfold merge.merge_loop2 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop2.body at hx
    unbind hx with ⟨o, it⟩, h1
    unfold alloc.vec.into_iter.IteratorIntoIter.next at h1
    split at h1
    rotate_left
    · next e => rw [is] at e; cases e
    cases same h1
    cases same hx
    cases same run
    exact ⟨[], by simp, [], by simp, .nil, .nil⟩
  | cons g gs ih =>
    intro es iter parts offs offs' start is sizes run
    cases es with
    | nil => cases sizes
    | cons e es =>
    rw [List.map_cons, ends] at sizes
    injection sizes with size sizes
    unfold merge.merge_loop2 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.merge_loop2.body at hx
    unbind hx with ⟨o, it⟩, h1
    have some_ : o = some e ∧ alloc.vec.Vec.val it = es := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h1
      split at h1
      · next e => rw [is] at e; cases e
      · next e => rw [is] at e; cases e; cases same h1; exact ⟨rfl, by simp⟩
    obtain ⟨rfl, tail⟩ := some_
    simp only [uncurry_apply_pair] at hx
    have step_ : ∃ (parts1 : alloc.vec.into_iter.IntoIter Part) (all : Part) (offs1 : alloc.vec.Vec Part), alloc.vec.Vec.push offs all = ok offs1 ∧
        x = cont (it, parts1, offs1, e) ∧ g.length ≤ (alloc.vec.Vec.val parts).length ∧ alloc.vec.Vec.val parts1 = (alloc.vec.Vec.val parts).drop g.length ∧
        all.val = (((alloc.vec.Vec.val parts).take g.length).map (·.val)).flatten := by
      split at hx
      · next lt =>
        have lt : start.val < e.val := by scalar_tac
        unbind hx with ⟨o1, parts1⟩, h2
        simp only [uncurry_apply_pair] at hx
        unbind hx with v, h3
        unbind hx with i, h4
        unbind hx with ⟨parts2, all⟩, h5
        simp only [uncurry_apply_pair] at hx
        unbind hx with offs1, h6
        cases expected h3
        have head : alloc.vec.Vec.val parts = v :: alloc.vec.Vec.val parts1 := by
          unfold alloc.vec.into_iter.IteratorIntoIter.next at h2
          split at h2
          · cases same h2
          · next e => cases same h2; exact e.trans (congrArg (v :: ·) (alloc.vec.Vec.from_val _ _).symm)
        have one : (1#usize : Std.Usize).val = 1 := rfl
        have i_ := plus (by first | exact .inl h4 | exact .inr h4) (by have := e.hBounds; scalar_tac)
        obtain ⟨a, b, c⟩ := taken_ok (n := g.length-1) (by omega) h5
        have len : g.length = (g.length-1)+1 := by omega
        refine ⟨parts2, all, offs1, h6, (same hx).symm, ?_, ?_, ?_⟩
        · rw [head, List.length_cons]; omega
        · rw [head, b, len, List.drop_succ_cons]; simp
        · rw [head, c, len, List.take_succ_cons]; simp
      · next no =>
        have none_ : g.length = 0 := by
          have : ¬ start.val < e.val := by scalar_tac
          omega
        unbind hx with offs1, h6
        exact ⟨parts, _, offs1, h6, (same hx).symm, by omega, by rw [none_]; rfl, by rw [none_]; simp⟩
    obtain ⟨parts1, all, offs1, h6, rfl, le, rest, all_⟩ := step_
    obtain ⟨new, a, ps, b, c, d⟩ := ih tail (by rw [sizes, size]) run
    refine ⟨all :: new, by rw [a, pushed h6]; simp, (alloc.vec.Vec.val parts).take g.length :: ps, ?_, .cons (by rw [List.length_take]; omega) c, .cons all_ d⟩
    rw [rest, List.drop_drop] at b
    rw [List.flatten_cons, List.append_assoc, List.flatten_cons, List.length_append, ← b, List.take_append_drop]

/-! ### All together -/

/-- The rows of a batch are right. -/
def PartOf (bytes : List Std.U8) (b : merge.Batch) (rows : Part) : Prop :=
  ∃ ts, Split b.bytes.val ts ∧ rows.val.map (·.1.val) = starts b.start.val ts ∧ List.Forall₂ (fun x t => Holds bytes (x : Std.U64 × Std.U64).2.val t) rows.val ts

theorem forall₂_append {α β : Type} {R : α → β → Prop} : ∀ {xs xs' : List α} {ys ys' : List β}, xs.length = ys.length →
    List.Forall₂ R (xs ++ xs') (ys ++ ys') → List.Forall₂ R xs ys ∧ List.Forall₂ R xs' ys'
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | x :: xs, _, y :: ys, _, len, h => by
    cases h with
    | cons one rest =>
      obtain ⟨a, b⟩ := forall₂_append (by simpa using len) rest
      exact ⟨.cons one a, b⟩

theorem grouped {α β : Type} {R : α → β → Prop} {gs : List (List α)} {ps : List (List β)} (sizes : List.Forall₂ (fun p g => p.length = g.length) ps gs) :
    List.Forall₂ R gs.flatten ps.flatten → List.Forall₂ (List.Forall₂ R) gs ps := by
  induction sizes with
  | nil => exact fun _ => .nil
  | cons one _ ih =>
    intro h
    rw [List.flatten_cons, List.flatten_cons] at h
    obtain ⟨a, b⟩ := forall₂_append one.symm h
    exact .cons a (ih b)

/-- The rows of its batches are those of an input. -/
theorem input_ok {bytes input : List Std.U8} {g : List merge.Batch} {p : List Part} (all : List.Forall₂ (PartOf bytes) g p) :
    ∀ {a : Nat}, Cuts input a g → ∃ ts, Split (input.drop a) ts ∧ ((p.map (·.val)).flatten).map (·.1.val) = starts a ts ∧
      List.Forall₂ (fun x t => Holds bytes (x : Std.U64 × Std.U64).2.val t) (p.map (·.val)).flatten ts := by
  induction all with
  | nil =>
    intro a cuts
    exact ⟨[], ⟨by rw [List.drop_eq_nil_of_le cuts]; rfl, by simp⟩, rfl, .nil⟩
  | cons one _ ih =>
    intro a cuts
    obtain ⟨start, here, -, rest⟩ := cuts
    obtain ⟨ts, split, first, holds⟩ := one
    obtain ⟨us, split', first', holds'⟩ := ih rest
    refine ⟨ts ++ us, here ▸ split.append split', ?_, ?_⟩
    · rw [List.map_cons, List.flatten_cons, List.map_append, first, first', starts_append, start, split.all]
    · rw [List.map_cons, List.flatten_cons]
      exact List.rel_append holds holds'

/-- The strings of a batch are strings of its input. -/
theorem Cuts.strings {input : List Std.U8} : ∀ {g : List merge.Batch} {a : Nat}, Cuts input a g → (∀ b ∈ g, ∃ ts, Split b.bytes.val ts) →
    ∃ us, Split (input.drop a) us ∧ ∀ b ∈ g, ∀ ts, Split b.bytes.val ts → ∀ t ∈ ts, t ∈ us := by
  intro g
  induction g with
  | nil => intro a c _; exact ⟨[], ⟨by rw [List.drop_eq_nil_of_le c]; rfl, by simp⟩, by simp⟩
  | cons b bs ih =>
    intro a c each
    obtain ⟨-, here, -, rest⟩ := c
    obtain ⟨us, split, all⟩ := ih rest fun b mem => each b (List.mem_cons_of_mem _ mem)
    obtain ⟨ts, own⟩ := each b List.mem_cons_self
    refine ⟨ts ++ us, here ▸ own.append split, fun b' mem ts' split' t tm => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [split'.unique own] at tm
      exact List.mem_append_left _ tm
    · exact List.mem_append_right _ (all b' mem ts' split' t tm)

theorem Cuts.fits {input : List Std.U8} : ∀ {g : List merge.Batch} {a : Nat}, Cuts input a g → ∀ b ∈ g, b.start.val+b.bytes.val.length ≤ input.length
  | b :: bs, a, ⟨start, _, le, rest⟩, c, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · exact Cuts.fits rest c mem

theorem mapped {T R T2 : Type} {inst : core.ops.function.Fn T2 T R} {par : Option bald_par.Par} {items : alloc.vec.Vec T} {f : T2} {out : alloc.vec.Vec R}
    (same_ : ∀ x y f', inst.FnMutInst.call_mut f x = ok (y, f') → f' = f ∧ inst.call f x = ok y)
    (run : merge.map inst par items f = ok out) : List.Forall₂ (fun x y => inst.call f x = ok y) items.val out.val := by
  unfold merge.map at run
  cases par with
  | some par =>
    unbind run with ii, h1
    unbind run with m, h2
    change (ok _ : Result _) = _ at h1
    cases same h1
    cases same h2
    exact each_all (ParLaws.collect_map (ParLaws.gives_vec par items) inst f run)
  | none =>
    unbind run with ii, h1
    unbind run with m, h2
    change (ok _ : Result _) = _ at h1
    cases same h1
    change (ok _ : Result _) = _ at h2
    cases same h2
    exact (collected (fun x y f' h => (same_ x y f' h).1) (.ofVec items) run).imp fun x y h => (same_ x y f h).2

/-- `enumerate` numbers items from its count on. -/
theorem counted {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (run : it.Yields i xs) (n : Std.Usize)
    (few : n.val+xs.length ≤ Std.Usize.max) :
    ∃ ps, (core.iter.traits.iterator.IteratorEnumerate it).Yields ⟨i, n⟩ ps ∧ ps.map (fun p => (p.1.val, p.2)) = (List.range' n.val xs.length).zip xs := by
  induction run generalizing n with
  | @nil i j stop =>
    refine ⟨[], .nil (t := ⟨j, n⟩) ?_, by simp⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next, stop]
  | @cons i j x xs step _ ih =>
    simp only [List.length_cons] at few
    obtain ⟨m, add, -, next⟩ := Straight.plusSize n 1#usize (by change _+1 ≤ _; omega)
    have next : m.val = n.val+1 := next
    obtain ⟨ps, more, all_⟩ := ih m (by omega)
    refine ⟨(n, x) :: ps, .cons (t := ⟨j, m⟩) ?_ more, by simp [all_, next, List.range'_succ]⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next, step, add]

theorem listed_ok {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (yields : it.Yields i xs) (few : xs.length ≤ Std.Usize.max)
    {v : alloc.vec.Vec T} (run : core.iter.traits.iterator.Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) i = ok v) : v.val = xs := by
  obtain ⟨w, run', is⟩ := yields.collect few
  rw [← same (run'.symm.trans run), is]

theorem below_max (x : Std.Usize) : x.val ≤ Std.Usize.max := by scalar_tac

/-- **What `merge` returns.** Each input is strings with a zero after each. For each string there is a row with the place where it starts
in the input and one where the merged bytes hold it, in order. The merged bytes consist of strings of the inputs. -/
theorem merge_ok (laid : LaysOut (σ := σ)) {par : Option bald_par.Par} {inputs : Slice (Slice Std.U8)}
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Part} (run : merge.merge par inputs = ok (bytes, offsets)) :
    List.Forall₂ (fun (i : Slice Std.U8) (rows : Part) => ∃ ts, Split i.val ts ∧ rows.val.map (·.1.val) = starts 0 ts ∧
      List.Forall₂ (fun x t => Holds bytes.val (x : Std.U64 × Std.U64).2.val t) rows.val ts) inputs.val offsets.val ∧
    ∃ ns, bytes.val = joined ns ∧ ∀ n ∈ ns, ∃ i ∈ inputs.val, ∃ ts, Split i.val ts ∧ n ∈ ts := by
  unfold merge.merge at run
  dsimp only at run
  unbind run with shards, h1
  unbind run with iter, h2
  unbind run with ⟨batches, es⟩, h3
  simp only [uncurry_apply_pair] at run
  unbind run with found, h4
  unbind run with v, h5
  unbind run with tables, h6
  unbind run with i1, h7
  unbind run with m, h8
  unbind run with i2, h9
  unbind run with iter1, h10
  unbind run with ⟨first, strings⟩, h11
  simp only [uncurry_apply_pair] at run
  unbind run with ⟨bytes', placed⟩, h12
  simp only [uncurry_apply_pair] at run
  unbind run with ii, h13
  unbind run with e, h14
  unbind run with numbered, h15
  unbind run with parts, h16
  unbind run with it, h17
  unbind run with iter2, h18
  unbind run with offsets', h19
  cases same run
  change (ok _ : Result _) = _ at h2
  cases same h2
  change (ok _ : Result _) = _ at h10
  cases same h10
  change (ok _ : Result _) = _ at h13
  cases same h13
  change (ok _ : Result _) = _ at h14
  cases same h14
  change (ok _ : Result _) = _ at h17
  cases same h17
  change (ok _ : Result _) = _ at h18
  cases same h18
  have few : shards.val ≤ 256 := by
    split at h1
    · rw [← same h1, merge.SHARDS]; decide
    · rw [← same h1]; decide
  have whole : ∀ {T : Type} (v : alloc.vec.Vec T), (alloc.vec.Vec.deref v).val = v.val := fun v => Slice.from_val _ _
  have over : ∀ {T : Type} (v : alloc.vec.Vec T), (core.iter.traits.iterator.IteratorSliceIter T).Yields ⟨alloc.vec.Vec.deref v, 0⟩ v.val := fun {T} v => by
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref v) 0
    rwa [List.drop_zero, whole] at this
  -- The batches of each input.
  obtain ⟨groups, batches_, es_, cuts⟩ := cuts_ok inputs.val (by
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice inputs 0
    rwa [List.drop_zero] at this) h3
  have batches_ : batches.val = groups.flatten := by rw [batches_]; simp
  have es_ : es.val.map (·.val) = ends 0 groups := by rw [es_]; simp [alloc.vec.Vec.with_capacity]
  -- What `find` makes of each.
  have finds := mapped (inst := merge.merge.closure.Insts.CoreOpsFunctionFnTupleBatchFound) (fun x y f' h => by
    change merge.merge.closure.Insts.CoreOpsFunctionFnMutTupleBatchFound.call_mut _ _ = _ at h
    unfold merge.merge.closure.Insts.CoreOpsFunctionFnMutTupleBatchFound.call_mut at h
    unbind h with w, h'
    cases same h
    exact ⟨rfl, h'⟩) h4
  -- The shards.
  obtain ⟨xs, yields, vals⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize shards
  have length_ : xs.length = shards.val := by simpa using congrArg List.length vals
  have v_ : v.val = xs := listed_ok yields (by rw [length_]; exact below_max shards) h5
  have uniques := mapped (inst := merge.merge.closure_1.Insts.CoreOpsFunctionFnTupleUsizePairVecShared3SliceU8VecVecU32) (fun x y f' h => by
    change merge.merge.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairVecShared3SliceU8VecVecU32.call_mut _ _ = _ at h
    unfold merge.merge.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairVecShared3SliceU8VecVecU32.call_mut at h
    unbind h with ⟨w, w'⟩, h'
    cases same h
    exact ⟨rfl, h'⟩) h6
  have many : tables.val.length = shards.val := by rw [← uniques.length_eq, v_, length_]
  obtain ⟨new, more, first_, strings_, count, joined_, taken⟩ := firsts_ok tables.val (over tables) h11
  have first_ : first.val = new := by rw [first_]; simp [alloc.vec.Vec.with_capacity]
  -- The parts.
  obtain ⟨ps, numbers, ps_⟩ := counted (.ofVec found) 0#usize (by have := found.property; simp)
  have numbered_ : numbered.val = ps := listed_ok numbers (by
    have := congrArg List.length ps_
    have cap := found.property
    simp at this
    omega) h15
  have done_ := mapped (inst := merge.merge.closure_3.Insts.CoreOpsFunctionFnTuplePairUsizeFoundVecPairU64U64) (fun x y f' h => by
    change merge.merge.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeFoundVecPairU64U64.call_mut _ _ = _ at h
    unfold merge.merge.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeFoundVecPairU64U64.call_mut at h
    unbind h with w, h'
    cases same h
    exact ⟨rfl, h'⟩) h16
  have psl : ps.length = found.val.length := by simpa using congrArg List.length ps_
  have right : List.Forall₂ (PartOf bytes.val) batches.val parts.val := by
    refine List.forall₂_iff_get.mpr ⟨by rw [finds.length_eq, ← done_.length_eq, numbered_, psl], fun i lb lp => ?_⟩
    have lf : i < found.val.length := by rw [← finds.length_eq]; exact lb
    have ln : i < numbered.val.length := by rw [numbered_, psl]; exact lf
    have found_ := (List.forall₂_iff_get.mp finds).2 i lb lf
    have part := (List.forall₂_iff_get.mp done_).2 i ln lp
    simp only [List.get_eq_getElem] at found_ part ⊢
    have pair : numbered.val[i].1.val = i ∧ numbered.val[i].2 = found.val[i] := by
      have := congrArg (·[i]?) ps_
      simp only [← numbered_, List.getElem?_map, List.getElem?_eq_getElem ln, Option.map_some] at this
      rw [List.getElem?_eq_getElem (by simpa using lf)] at this
      simpa using this
    generalize numbered.val[i] = pair_ at part pair
    obtain ⟨b, f⟩ := pair_
    obtain ⟨b_, rfl⟩ := pair
    have fits : batches.val[i].start.val+batches.val[i].bytes.val.length ≤ Std.Usize.max := by
      have mem : batches.val[i] ∈ groups.flatten := by rw [← batches_]; exact List.getElem_mem lb
      obtain ⟨g, gm, mem⟩ := List.mem_flatten.mp mem
      obtain ⟨k, lk, rfl⟩ := List.mem_iff_getElem.mp gm
      have cut := (List.forall₂_iff_get.mp cuts).2 k (by rw [cuts.length_eq]; exact lk) lk
      have := cut.fits _ mem
      exact Nat.le_trans this (Slice.property _)
    obtain ⟨ts, split, starts_, small, length, each⟩ := find_ok few fits found_
    have known : Found batches.val[i] tables.val.length found.val[i] ts := ⟨split, starts_, fun x mem => by rw [many]; exact small x mem, by rw [length, many], each⟩
    have good : ∀ (s : Nat) (t : Table), tables.val[s]? = some t → ∃ row r, t.2.val[b.val]? = some row ∧ found.val[i].shards.val[s]? = some r ∧
        List.Forall₂ (Good bytes.val placed.val first.val s) row.val (texts r) := by
      intro s t at_
      have lt : s < tables.val.length := (List.getElem?_eq_some_iff.mp at_).1
      have lv : s < v.val.length := by rw [uniques.length_eq]; exact lt
      have uniq := (List.forall₂_iff_get.mp uniques).2 s lv lt
      simp only [List.get_eq_getElem] at uniq
      rw [show tables.val[s] = t from (List.getElem?_eq_some_iff.mp at_).2] at uniq
      have number : v.val[s].val = s := by
        have := congrArg (·[s]?) vals
        simp only [← v_, List.getElem?_map, List.getElem?_eq_getElem lv, Option.map_some] at this
        rw [List.getElem?_range' (by rw [← many]; simpa using lt)] at this
        simpa using this
      obtain ⟨uni, ids⟩ := t
      have rows := (shard_ok uniq).1
      have li : i < ids.val.length := by rw [rows.length_eq]; exact lf
      obtain ⟨r, r_, names⟩ := (List.forall₂_iff_get.mp rows).2 i li lf
      simp only [List.get_eq_getElem] at r_ names
      rw [number] at r_
      refine ⟨ids.val[i], r, (by rw [b_]; exact List.getElem?_eq_getElem li), r_, ?_⟩
      refine List.Forall₂.imp (fun id tx nm => ?_) names
      obtain ⟨x, xi, rfl⟩ := nm
      obtain ⟨a, one, two⟩ := joined_ s _ at_
      have placed_ := two id.val x xi
      obtain ⟨o, three, four⟩ := (laid par (alloc.vec.Vec.deref strings) bytes placed h12).1 (a.val+id.val) x (by rw [whole]; exact placed_)
      exact ⟨a, o, (by rw [first_]; exact one), three, four⟩
    obtain ⟨x, y⟩ := part_ok known good part
    exact ⟨ts, split, x, y⟩
  -- Where the merged strings are from.
  have sources : ∃ ns, bytes.val = joined ns ∧ ∀ n ∈ ns, ∃ i ∈ inputs.val, ∃ ts, Split i.val ts ∧ n ∈ ts := by
    obtain ⟨ns, from_, is⟩ := (laid par (alloc.vec.Vec.deref strings) bytes placed h12).2
    refine ⟨ns, is, fun n mem => ?_⟩
    obtain ⟨x, xm, rfl⟩ := from_ n mem
    rw [whole, strings_] at xm
    obtain ⟨t, tm, xt⟩ := taken x (by simpa [alloc.vec.Vec.with_capacity] using xm)
    obtain ⟨s, ls, rfl⟩ := List.mem_iff_getElem.mp tm
    have lv : s < v.val.length := by rw [uniques.length_eq]; exact ls
    have uniq := (List.forall₂_iff_get.mp uniques).2 s lv ls
    obtain ⟨f, fm, r, r_, named⟩ := (shard_ok (strings := (tables.val[s]).1) (ids := (tables.val[s]).2) uniq).2 x xt
    obtain ⟨j, lf, rfl⟩ := List.mem_iff_getElem.mp fm
    have lb : j < batches.val.length := by rw [finds.length_eq]; exact lf
    have bm : batches.val[j] ∈ groups.flatten := by rw [← batches_]; exact List.getElem_mem lb
    obtain ⟨g, gm, bg⟩ := List.mem_flatten.mp bm
    obtain ⟨k, lk, rfl⟩ := List.mem_iff_getElem.mp gm
    have li : k < inputs.val.length := by rw [cuts.length_eq]; exact lk
    have cut := (List.forall₂_iff_get.mp cuts).2 k li lk
    have fits : batches.val[j].start.val+batches.val[j].bytes.val.length ≤ Std.Usize.max := Nat.le_trans (cut.fits _ bg) (Slice.property _)
    obtain ⟨ts, split, -, -, -, each⟩ := find_ok few fits ((List.forall₂_iff_get.mp finds).2 j lb lf)
    have mem : x.val ∈ ts := by
      rw [each _ r r_] at named
      unfold select at named
      obtain ⟨p, pm, is⟩ := List.mem_map.mp named
      exact is ▸ (List.of_mem_zip (List.mem_filter.mp pm).1).2
    obtain ⟨us, split', all⟩ := cut.strings fun b mem => by
      have mem : b ∈ batches.val := by rw [batches_]; exact List.mem_flatten.mpr ⟨_, gm, mem⟩
      obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
      obtain ⟨ts, split, -⟩ := (List.forall₂_iff_get.mp right).2 i lt (by rw [← right.length_eq]; exact lt)
      exact ⟨ts, split⟩
    rw [List.drop_zero] at split'
    exact ⟨_, List.getElem_mem li, us, split', all _ bg ts split _ mem⟩
  refine ⟨?_, sources⟩
  -- The parts of each input.
  obtain ⟨news, offsets_, qs, all_, sizes, flats⟩ := regroup_ok groups rfl (by rw [es_]; rfl) h19
  have offsets_ : offsets.val = news := by rw [offsets_]; simp [alloc.vec.Vec.with_capacity]
  have parts_ : parts.val = qs.flatten := by
    have : (alloc.vec.Vec.val parts).drop groups.flatten.length = [] := List.drop_eq_nil_of_le (by rw [← batches_, ← right.length_eq])
    rw [this, List.append_nil] at all_
    exact all_
  rw [batches_, parts_] at right
  have groups_ := grouped sizes right
  rw [offsets_]
  refine List.forall₂_iff_get.mpr ⟨by rw [cuts.length_eq, groups_.length_eq, flats.length_eq], fun i li ln => ?_⟩
  have lg : i < groups.length := by rw [← cuts.length_eq]; exact li
  have lq : i < qs.length := by rw [← groups_.length_eq]; exact lg
  have cut := (List.forall₂_iff_get.mp cuts).2 i li lg
  have flat := (List.forall₂_iff_get.mp flats).2 i ln lq
  obtain ⟨ts, split, x, y⟩ := input_ok ((List.forall₂_iff_get.mp groups_).2 i lg lq) cut
  rw [List.drop_zero] at split
  rw [← flat] at x y
  exact ⟨ts, split, x, y⟩

#print axioms merge_ok

end MergeStrings
