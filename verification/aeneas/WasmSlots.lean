import WasmValues
import PartialLoop
import OverflowMode
import WasmCut

/-! Table entries follow each other from the first one, and so do the numbers of the module's own globals and tags. -/
open Aeneas Aeneas.Std Result bald_wasm_values PartialLoop core.iter.traits.iterator
namespace WasmSlots
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-! ## Table entries -/

/-- What a list of insertions has for a key, latest first. -/
def held (l : List (Std.U64 × Std.U64)) (k : Std.U64) : Option Std.U64 := (l.find? (·.1 = k)).map Prod.snd

@[simp] theorem held_cons (k x q : Std.U64) (l) : held ((k, x) :: l) q = if k = q then some x else held l q := by
  unfold held
  by_cases e : k = q <;> simp [e]

theorem map_get {A : Type} (h1 : core.hash.Hash Std.U64) (h2 : core.hash.BuildHasher foldhash.fast.RandomState foldhash.fast.FoldHasher)
    (a : allocator_api2.stable.alloc.Allocator A) (h3 : core.hash.Hash Std.U64) (m : List (Std.U64 × Std.U64)) (q : Std.U64) :
    hashbrown_1.map.HashMap.get core.cmp.EqU64 h1 h2 a h3 (equivalent.Equivalent.Blanket core.cmp.EqU64 (core.borrow.Borrow.Blanket Std.U64)) m q =
      ok (held m q) := by
  unfold hashbrown_1.map.HashMap.get
  induction m with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, v⟩ := x
    rw [List.foldr_cons, ih, held_cons]
    simp only [equivalent.Equivalent.Blanket, equivalent.Equivalent.Blanket.equivalent, core.borrow.Borrow.Blanket, bind_tc_ok]
    by_cases e : k = q
    · subst e; simp [core.borrow.Borrow.Blanket.borrow]
    · simp [core.borrow.Borrow.Blanket.borrow, e, Ne.symm e]

/-- The entries of the first `n` functions, from `base` on. -/
structure Slots (functions : List Std.U64) (base n : Nat) (f : Std.U64 → Option Std.U64) : Prop where
  here : ∀ (i : Nat) k, i < n → functions[i]? = some k → ∃ x, f k = some x ∧ x.val = base+i
  none_ : ∀ k, (∀ i < n, functions[i]? ≠ some k) → f k = none

theorem Slots.step {functions : List Std.U64} {base n : Nat} {l : List (Std.U64 × Std.U64)} (once : functions.Nodup)
    (h : Slots functions base n (held l)) {k x : Std.U64} (at_ : functions[n]? = some k) (value : x.val = base+n) :
    Slots functions base (n+1) (held ((k, x) :: l)) := by
  refine ⟨fun i q lt hi => ?_, fun q out => ?_⟩
  · rw [held_cons]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | l
    · have ne : k ≠ q := by
        intro e
        subst e
        obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp hi
        obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp at_
        exact absurd (once.getElem_inj_iff.mp (a.trans b.symm)) (Nat.ne_of_lt l)
      rw [ite_eq_right ne]
      exact h.here i q l hi
    · subst l
      have : q = k := Option.some.inj (hi.symm.trans at_)
      subst this
      exact ⟨x, by simp, value⟩
  · rw [held_cons, ite_eq_right fun e => out n (Nat.lt_succ_self n) (by rw [at_, e])]
    exact h.none_ q fun i lt => out i (Nat.lt_succ_of_lt lt)

theorem base_plus {b i z : Std.U64} (room : b.val+i.val < 2^64) (h : b + i = ok z ∨ lift (Std.U64.wrapping_add b i) = ok z) : z.val = b.val+i.val := by
  obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.U64.add_spec (x := b) (y := i) (by scalar_tac))
  rcases h with h | h
  · rw [← ok_inj (add.symm.trans h)]; exact eq
  · rw [← ok_inj h, ← eq]
    exact congrArg UScalar.val (OverflowMode.add64 add).2

/-- The next place and element, if there is one. -/
theorem enum_next {T : Type} {e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter T) e) fun r =>
      (r.1 = none → e.iter.slice.val.length ≤ e.iter.i) ∧
      ∀ c x, r.1 = some (c, x) → c = e.count ∧ e.iter.slice.val[e.iter.i]? = some x ∧ r.2.iter.slice = e.iter.slice ∧ r.2.iter.i = e.iter.i+1 ∧
        r.2.count.val = e.count.val+1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine Gives.step fun ⟨o, it⟩ next => ?_
  obtain ⟨slice, ends, more⟩ := next_element _ next
  cases o with
  | none => exact Gives.ret ⟨fun _ => (ends rfl).1, nofun⟩
  | some y =>
    obtain ⟨here, moved⟩ := more _ rfl
    refine Gives.step fun c plus => Gives.ret ⟨nofun, fun c' x eq => ?_⟩
    cases eq
    refine ⟨rfl, here, slice, moved, ?_⟩
    have := UScalar.add_equiv e.count 1#usize
    rw [plus] at this
    simpa using this.2.1

theorem cast64 (n : Std.Usize) : (UScalar.cast .U64 n).val = n.val := by
  have small : n.val ≤ Std.Usize.max := by scalar_tac
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small ?_)
  rcases System.Platform.numBits_eq with e | e <;> simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, e]

section
variable {functions : Slice Std.U64} {base : Std.U64} (once : functions.val.Nodup) (room : base.val+functions.val.length ≤ 2^64)
include once room

/-- One function more. -/
theorem next_slot {e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64)} {l : List (Std.U64 × Std.U64)} {o it}
    (slice : e.iter.slice = functions) (counted : e.count.val = e.iter.i) (h : Slots functions.val base.val e.iter.i (held l))
    (next : core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter Std.U64) e = ok (o, it)) :
    (o = none → Slots functions.val base.val functions.val.length (held l)) ∧ ∀ i k, o = some (i, k) → it.iter.slice = functions ∧ it.count.val = it.iter.i ∧
      ∀ j x, lift (UScalar.cast .U64 i) = ok j → (base + j = ok x ∨ lift (Std.U64.wrapping_add base j) = ok x) →
        Slots functions.val base.val it.iter.i (held ((k, x) :: l)) := by
  obtain ⟨ends, more⟩ := enum_next _ next
  refine ⟨fun e0 => ?_, fun i k e0 => ?_⟩
  · have := ends e0
    rw [slice] at this
    refine ⟨fun i k lt at_ => h.here i k (by omega) at_, fun k out => h.none_ k fun i lt at_ => ?_⟩
    exact out i (List.getElem?_eq_some_iff.mp at_).1 at_
  · obtain ⟨rfl, here, slice', moved, count'⟩ := more i k e0
    rw [slice] at here
    have lt := (List.getElem?_eq_some_iff.mp here).1
    refine ⟨slice'.trans slice, by rw [count', moved, counted], fun j x c plus => ?_⟩
    have c : j.val = e.iter.i := by rw [← ok_inj c, cast64, counted]
    have plus := base_plus (by omega) plus
    rw [moved]
    exact h.step once here (by rw [plus, c])

/-- **Entries follow each other from `base` on,** and other functions have none. -/
theorem slots_ok : Gives (values.TableIndices.new functions base) fun t =>
    ∃ f, (∀ k, values.TableIndices.get t k = ok (f k)) ∧ Slots functions.val base.val functions.val.length f := by
  have nothing : Slots functions.val base.val 0 (held []) := ⟨by simp, fun _ _ => rfl⟩
  unfold values.TableIndices.new
  refine Gives.step fun it _ => Gives.step fun ⟨first, last⟩ _ => Gives.step fun i1 _ => Gives.step fun o bounds => ?_
  cases o with
  | some range =>
    have fresh : range.2.2 = [] := by
      have bounds := ok_inj bounds
      split at bounds
      · rw [← Option.some.inj bounds]
      · cases bounds
    refine Gives.step fun it iter => Gives.step fun e enum => Gives.step fun range1 walked => Gives.ret ?_
    cases ok_inj iter
    cases ok_inj enum
    refine ⟨held range1.2.2, fun k => ?_, ?_⟩
    · rw [values.TableIndices.get]; rfl
    unfold values.TableIndices.new_loop2 at walked
    refine Gives.loops (inv := fun x => x.1.iter.slice = functions ∧ x.1.count.val = x.1.iter.i ∧ Slots functions.val base.val x.1.iter.i (held x.2.2.2))
      (post := fun r : bald_ragged_table.dense.DenseRange Std.U64 => Slots functions.val base.val functions.val.length (held r.2.2)) ?_
      ⟨rfl, rfl, by simp only [fresh]; exact nothing⟩ _ walked
    rintro ⟨e, t⟩ ⟨slice, counted, h⟩
    unfold values.TableIndices.new_loop2.body
    refine Gives.step fun ⟨o, it⟩ next => ?_
    obtain ⟨ends, more⟩ := next_slot once room slice counted h next
    cases o with
    | none => exact Gives.ret (ends rfl)
    | some p =>
      obtain ⟨i, k⟩ := p
      obtain ⟨slice', counted', add⟩ := more i k rfl
      refine Gives.step fun j c => Gives.step fun x plus => Gives.step fun ⟨old, t1⟩ put => Gives.ret ⟨slice', counted', ?_⟩
      have := add j x c (by first | exact .inl plus | exact .inr plus)
      unfold bald_ragged_table.dense.DenseRange.insert at put
      split at put
      · cases ok_inj put; exact this
      · simp at put
  | none =>
    refine Gives.step fun m empty => Gives.step fun it iter => Gives.step fun e enum => Gives.step fun m1 walked => Gives.ret ?_
    cases ok_inj empty
    cases ok_inj iter
    cases ok_inj enum
    refine ⟨held m1, fun k => ?_, ?_⟩
    · rw [values.TableIndices.get]; exact map_get _ _ _ _ _ _
    unfold values.TableIndices.new_loop1 at walked
    refine Gives.loops (inv := fun x => x.1.iter.slice = functions ∧ x.1.count.val = x.1.iter.i ∧ Slots functions.val base.val x.1.iter.i (held x.2))
      (post := fun r : List (Std.U64 × Std.U64) => Slots functions.val base.val functions.val.length (held r)) ?_ ⟨rfl, rfl, nothing⟩ _ walked
    rintro ⟨e, t⟩ ⟨slice, counted, h⟩
    unfold values.TableIndices.new_loop1.body
    refine Gives.step fun ⟨o, it⟩ next => ?_
    obtain ⟨ends, more⟩ := next_slot once room slice counted h next
    cases o with
    | none => exact Gives.ret (ends rfl)
    | some p =>
      obtain ⟨i, k⟩ := p
      obtain ⟨slice', counted', add⟩ := more i k rfl
      refine Gives.step fun j c => Gives.step fun x plus => Gives.step fun ⟨old, t1⟩ put => Gives.ret ⟨slice', counted', ?_⟩
      have := add j x c (by first | exact .inl plus | exact .inr plus)
      unfold hashbrown_1.map.HashMap.insert at put
      obtain ⟨_, _, put⟩ := bound put
      cases ok_inj put
      exact this
end

/-! ## Numbers one after another -/

abbrev Key := Std.Usize × Std.Usize

/-- Each function has one entry, and is known. That holds for no functions, and `add` is the only way to change them. -/
structure Once (e : numbers.Entries) : Prop where
  once : e.functions.val.Nodup
  known : ∀ x, x ∈ (e.known : List Std.U64) ↔ x ∈ e.functions.val

theorem known_ok (m : List Std.U64) (x : Std.U64) :
    m.foldr (fun y rest => do
      let same ← core.cmp.EqU64.partialEqInst.eq x y
      if same then ok true else rest) (ok false) = (ok (decide (x ∈ m)) : Result Bool) := by
  induction m with
  | nil => rfl
  | cons y m ih =>
    rw [List.foldr_cons, ih]
    by_cases e : x = y
    · subst e; simp
    · simp [e]

/-- **A function gets one entry,** after the others, unless it has one. -/
theorem add_ok {e : numbers.Entries} (h : Once e) (x : Std.U64) : Gives (numbers.Entries.add e x) fun e' =>
    Once e' ∧ e'.functions.val = if x ∈ e.functions.val then e.functions.val else e.functions.val ++ [x] := by
  unfold numbers.Entries.add
  refine Gives.step fun ⟨new, known⟩ put => ?_
  unfold hashbrown_1.set.HashSet.insert at put
  rw [known_ok] at put
  obtain ⟨k, one, put⟩ := bound put
  cases ok_inj one
  cases ok_inj put
  by_cases old : x ∈ e.functions.val
  · have there := (h.known x).mpr old
    simp only [there, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, old]
    exact .ret ⟨h, rfl⟩
  · have there : x ∉ (e.known : List Std.U64) := fun m => old ((h.known x).mp m)
    simp only [there, decide_false, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, old]
    refine Gives.step fun v push => .ret ?_
    have v_ := pushed _ push
    refine ⟨⟨?_, fun y => ?_⟩, v_⟩
    · show v.val.Nodup
      rw [v_, List.nodup_append]
      exact ⟨h.once, by simp, fun a ha b hb same => old (List.mem_singleton.mp hb ▸ same ▸ ha)⟩
    · show y ∈ x :: (e.known : List Std.U64) ↔ y ∈ v.val
      rw [v_, List.mem_cons, h.known, List.mem_append, List.mem_singleton, or_comm]

/-- What a table has for an object and one of its items. -/
def cell (t : List (List (Option Std.U32))) (k : Key) : Option Std.U32 :=
  (((t[k.1.val]?).bind fun r => if h : r.length ≤ Std.Usize.max then some (Slice.from r h) else none).bind (·.val[k.2.val]?)).join

theorem get_ok (r : values.IndexedValues Std.U32) (k : Key) : values.IndexedValues.get r k = ok (cell r.entries k) := by
  obtain ⟨o, i⟩ := k
  unfold cell
  cases e : (r.entries : List (List (Option Std.U32)))[o.val]?.bind fun r => if h : r.length ≤ Std.Usize.max then some (Slice.from r h) else none with
  | none => simp [values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some s =>
    have : s[i]? = s.val[i.val]? := by simp
    cases e1 : s.val[i.val]? with
    | none => simp [values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, e1, core.option.Try.branch, core.option.FromResidual.from_residual,
        core.slice.Slice.get, core.slice.index.Usize.get]
    | some x =>
      cases x <;> simp [values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, e1, core.option.Try.branch, core.slice.Slice.get,
        core.slice.index.Usize.get, core.option.Option.as_ref]

theorem insert_ok (r : values.IndexedValues Std.U32) (k : Key) (x : Std.U32) :
    Gives (values.IndexedValues.insert r k x) fun q => cell q.2.entries k = some x ∧ ∀ k', k' ≠ k → cell q.2.entries k' = cell r.entries k' := by
  obtain ⟨o, i⟩ := k
  unfold values.IndexedValues.insert
  refine Gives.step fun ⟨s, back⟩ row => Gives.step fun ⟨old, set⟩ took => Gives.step fun ⟨a, b⟩ replaced => Gives.ret ?_
  cases ok_inj replaced
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut at row
  split at row
  next line there =>
    split at row
    next small =>
      have row := (by simpa using row : Slice.from line small = s ∧ _ = back)
      obtain ⟨rfl, rfl⟩ := row
      unfold Slice.index_mut_usize at took
      obtain ⟨y, one, took⟩ := bound took
      have took := (by simpa using took : y = old ∧ _ = set)
      obtain ⟨rfl, rfl⟩ := took
      have lt : i.val < line.length := by
        unfold Slice.index_usize at one
        split at one
        · simp at one
        next z here => exact (List.getElem?_eq_some_iff.mp (by simpa using here : line[i.val]? = some z)).1
      have lo := (List.getElem?_eq_some_iff.mp there).1
      have size : (line.set i.val (some x)).length ≤ Std.Usize.max := by rw [List.length_set]; exact small
      refine ⟨?_, fun k' ne => ?_⟩
      · simp [cell, List.getElem?_set, lo, lt, size, small]
      · simp only [cell, Slice.set_val_eq, Slice.from_val]
        rw [List.getElem?_set]
        by_cases same : o.val = k'.1.val
        · have other : i.val ≠ k'.2.val := fun e => ne (Prod.ext (UScalar.eq_of_val_eq same.symm) (UScalar.eq_of_val_eq e.symm))
          rw [← same, ite_eq_left rfl, ite_eq_left lo, there]
          simp only [Option.bind_some, size, small, ↓reduceDIte, Slice.from_val]
          rw [List.getElem?_set, ite_eq_right other]
        · rw [ite_eq_right same]
    · simp at row
  · simp at row

theorem fold_inv {S T : Type} {f : S → T → Result S} {inv : S → Prop} (step : ∀ s x, inv s → Gives (f s x) inv) :
    ∀ (xs : List T) (s : S), inv s → Gives (xs.foldlM f s) inv := by
  intro xs
  induction xs with
  | nil => intro s h; exact Gives.ret h
  | cons x xs ih =>
    intro s h
    rw [List.foldlM_cons]
    exact Gives.step fun s1 ran => ih s1 (step s x h s1 ran)

/-- A new table is empty. -/
theorem new_ok {T I : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (lengths : T) :
    Gives (values.IndexedValues.new Std.U32 inst lengths) fun r => ∀ k, cell r.entries k = none := by
  unfold values.IndexedValues.new
  refine Gives.step fun t made => Gives.ret fun k => ?_
  have all : ∀ row ∈ (t : List (List (Option Std.U32))), ∀ x ∈ row, x = none := by
    unfold bald_ragged_table.RaggedTable.from_fn at made
    obtain ⟨it, _, made⟩ := bound made
    obtain ⟨sizes, _, made⟩ := bound made
    obtain ⟨⟨rows, n, f⟩, filled, made⟩ := bound made
    cases ok_inj made
    refine fold_inv (inv := fun s : List (List (Option Std.U32)) × Std.Usize × Unit => ∀ row ∈ s.1, ∀ x ∈ row, x = none) ?_ sizes _ (by simp) _ filled
    rintro ⟨rows, r, f⟩ n h
    refine Gives.step fun ⟨row, _, f1⟩ inner => Gives.step fun r1 _ => Gives.ret ?_
    have := fold_inv (inv := fun s : List (Option Std.U32) × Std.Usize × Unit => ∀ x ∈ s.1, x = none) (by
      rintro ⟨row, c, f⟩ _ h
      refine Gives.step fun ⟨x, f1⟩ call => Gives.step fun c1 _ => Gives.ret ?_
      cases ok_inj call
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact h y hy
      · exact List.mem_singleton.mp hy) _ _ (by simp) _ inner
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h q hq
    · rw [List.mem_singleton.mp hq]; exact this
  unfold cell
  cases e : t[k.1.val]? with
  | none => rfl
  | some row =>
    simp only [Option.bind_some]
    split
    · simp only [Option.bind_some, Slice.from_val]
      cases e' : row[k.2.val]? with
      | none => rfl
      | some x => rw [all row (List.mem_of_getElem? e) x (List.mem_of_getElem? e')]; rfl
    · rfl

/-- **Items have one number after another from `first` on,** and nothing else has one. -/
theorem numbered_ok {T I Q J : Type} (sizes : core.iter.traits.collect.IntoIterator T Std.Usize I) (inst : core.iter.traits.collect.IntoIterator Q Key J)
    (lengths : T) (items : Q) (first : Std.U32) (xs : List Key) (once : xs.Nodup) (room : first.val+xs.length < 2^32)
    (walks : ∀ it, inst.into_iter items = ok it → inst.iteratorInst.Yields it xs)
    (counts : ∀ it, inst.iteratorInst.enumerate it = ok ⟨it, 0#usize⟩) :
    Gives (values.IndexedValuesU32.numbered sizes inst lengths items first) fun r => ∃ f : Key → Option Std.U32, (∀ k, values.IndexedValues.get r k = ok (f k)) ∧
      (∀ (i : Nat) k, xs[i]? = some k → ∃ x, f k = some x ∧ x.val = first.val+i) ∧ ∀ k, k ∉ xs → f k = none := by
  unfold values.IndexedValuesU32.numbered
  refine Gives.step fun empty made => Gives.step fun it iter => Gives.step fun e enum => ?_
  cases ok_inj ((counts it).symm.trans enum)
  have none_ := new_ok sizes lengths _ made
  intro r walked
  refine ⟨cell r.entries, get_ok r, ?_⟩
  unfold values.IndexedValuesU32.numbered_loop at walked
  refine Gives.loops (inv := fun x => ∃ n, inst.iteratorInst.Yields x.1.iter (xs.drop n) ∧ n ≤ xs.length ∧ x.1.count.val = n ∧
      (∀ (i : Nat) k, i < n → xs[i]? = some k → ∃ y, cell x.2.entries k = some y ∧ y.val = first.val+i) ∧ ∀ k, k ∉ xs → cell x.2.entries k = none)
    (post := fun r => (∀ (i : Nat) k, xs[i]? = some k → ∃ x, cell r.entries k = some x ∧ x.val = first.val+i) ∧ ∀ k, k ∉ xs → cell r.entries k = none) ?_
    ⟨0, walks it iter, Nat.zero_le _, rfl, by simp, fun k _ => none_ k⟩ r walked
  rintro ⟨⟨it, count⟩, t⟩ ⟨n, rest, le, at_, done, others⟩
  simp only at rest le at_ done others
  unfold values.IndexedValuesU32.numbered_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
  refine Gives.step fun ⟨o, it1⟩ outer => ?_
  obtain ⟨⟨o', it'⟩, step, outer⟩ := bound outer
  generalize e : xs.drop n = tail at rest
  cases rest with
  | nil ends =>
    cases ok_inj (ends.symm.trans step)
    cases ok_inj outer
    have := List.drop_eq_nil_iff.mp e
    exact Gives.ret ⟨fun i k hi => done i k (by have := (List.getElem?_eq_some_iff.mp hi).1; omega) hi, others⟩
  | @cons _ t1 y ys more rest =>
    cases ok_inj (more.symm.trans step)
    obtain ⟨count1, plus, outer⟩ := bound outer
    cases ok_inj outer
    have here : xs[n]? = some y := by rw [← List.head?_drop, e]; rfl
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have e1 : xs.drop (n+1) = ys := by rw [← List.tail_drop, e]; rfl
    have more_ : count1.val = n+1 := by
      have := UScalar.add_equiv count 1#usize
      rw [plus] at this
      have := this.2.1
      simp at this
      omega
    refine Gives.step fun j c => Gives.step fun next sum => Gives.step fun ⟨old, t2⟩ put => Gives.ret ?_
    have c : j.val = n := by
      rw [← ok_inj c, UScalar.cast_val_eq, at_]
      exact Nat.mod_eq_of_lt (by show n < 2^32; omega)
    have at_ : next.val = first.val+n := by
      obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.U32.add_spec (x := first) (y := j) (by scalar_tac))
      have : v = next := by
        first
          | exact ok_inj (add.symm.trans sum)
          | (have spec := UScalar.add_equiv first j
             rw [add] at spec
             exact ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm).symm.trans (ok_inj sum))
      rw [← this, eq, c]
    obtain ⟨new, same⟩ := insert_ok t y next _ put
    simp only at new same
    refine ⟨n+1, by rw [e1]; exact rest, lt, more_, fun i k small hi => ?_, fun k out => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
      · have ne : k ≠ y := by
          intro eq
          subst eq
          obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp hi
          obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp here
          exact absurd (once.getElem_inj_iff.mp (a.trans b.symm)) (Nat.ne_of_lt l)
        obtain ⟨z, a, b⟩ := done i k l hi
        exact ⟨z, by rw [same k ne]; exact a, b⟩
      · subst l
        have : k = y := Option.some.inj (hi.symm.trans here)
        subst this
        exact ⟨next, new, at_⟩
    · rw [same k fun eq => out (by rw [eq]; exact List.mem_of_getElem? here)]
      exact others k out

#print axioms map_get
#print axioms slots_ok
#print axioms add_ok
#print axioms numbered_ok
end WasmSlots
