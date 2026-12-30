import WasmValues
import PartialLoop
import WasmCut

/-! `SymbolValues` is a map from symbols to numbers: a symbol has what was last stored for it. The largest number has a mark in a second table,
as an entry with that number and no mark is empty. -/
open Aeneas Aeneas.Std Result bald_wasm_values PartialLoop core.iter.traits.iterator
namespace WasmSymbolMap
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Key := Std.Usize × Std.Usize

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem step_of {α β : Type} {m : Result α} {f : α → Result β} {a : α} {r : Result β} (h : m = ok a) (g : f a = r) : (do let x ← m; f x) = r := by
  subst h; simpa using g

theorem slice_ok {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  next z here => rw [← ok_inj h]; simpa using here

theorem minus {a b c : Std.Usize} (le : b.val ≤ a.val) (h : a - b = ok c ∨ lift (Std.Usize.wrapping_sub a b) = ok c) : c.val = a.val-b.val := by
  obtain ⟨v, sub, eq⟩ := Wasm.Cut.returned (Std.Usize.sub_spec (x := a) (y := b) le)
  have eq : v.val = a.val-b.val := by have := eq.1; omega
  rcases h with h | h
  · rw [← ok_inj (sub.symm.trans h)]; exact eq
  · have spec := UScalar.sub_equiv a b
    rw [sub] at spec
    have : v = c := ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm).symm.trans (ok_inj h)
    rw [← this]; exact eq

/-- What a table has at a place. -/
def at_ {T : Type} (t : List (List T)) (k : Key) : Option T := (t[k.1.val]?).bind (·[k.2.val]?)

/-- Rows that a slice can hold. -/
def Small {T : Type} (t : List (List T)) : Prop := ∀ r ∈ t, r.length ≤ Std.Usize.max

/-- A row of the table, to change one entry of it. -/
theorem change {T : Type} {t : List (List T)} {k : Key} {s : Slice T} {back : Slice T → List (List T)}
    (row : bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut t k.1 = ok (s, back)) :
    ∃ line, t[k.1.val]? = some line ∧ s.val = line ∧ ∀ (x : T) (s' : Slice T), s'.val = line.set k.2.val x → k.2.val < line.length →
      at_ (back s') k = some x ∧ (∀ q, q ≠ k → at_ (back s') q = at_ t q) ∧ (back s').map List.length = t.map List.length := by
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut at row
  split at row
  next line there =>
    split at row
    next small =>
      have row := (by simpa using row : Slice.from line small = s ∧ _ = back)
      obtain ⟨rfl, rfl⟩ := row
      have lo := (List.getElem?_eq_some_iff.mp there).1
      refine ⟨line, there, Slice.from_val _ _, fun x s' is_ lt => ⟨?_, fun q ne => ?_, ?_⟩⟩
      · simp [at_, is_, List.getElem?_set, lo, lt]
      · simp only [at_, is_]
        rw [List.getElem?_set]
        by_cases same : k.1.val = q.1.val
        · have other : k.2.val ≠ q.2.val := fun e => ne (Prod.ext (UScalar.eq_of_val_eq same.symm) (UScalar.eq_of_val_eq e.symm))
          rw [← same, ite_eq_left rfl, ite_eq_left lo, there]
          simp only [Option.bind_some]
          rw [List.getElem?_set, ite_eq_right other]
        · rw [ite_eq_right same]
      · rw [List.map_set, is_, List.length_set]
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_set]
        split
        next e =>
          subst e
          have := (List.getElem?_eq_some_iff.mp there).2
          simp [lo, this]
        · rfl
    · simp at row
  · simp at row

/-- An entry of the row, with what puts another there. -/
theorem entry {T : Type} {s : Slice T} {i : Std.Usize} {old : T} {set : T → Slice T} (h : Slice.index_mut_usize s i = ok (old, set)) :
    s.val[i.val]? = some old ∧ ∀ x, (set x).val = s.val.set i.val x := by
  unfold Slice.index_mut_usize at h
  obtain ⟨y, one, h⟩ := bound h
  have h := (by simpa using h : y = old ∧ _ = set)
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, fun x => by simp⟩
  unfold Slice.index_usize at one
  split at one
  · simp at one
  next z here => rw [← ok_inj one]; simpa using here

theorem updated {T : Type} {s s' : Slice T} {i : Std.Usize} {x : T} (h : Slice.update s i x = ok s') : i.val < s.val.length ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  next y here => rw [← ok_inj h]; exact ⟨(List.getElem?_eq_some_iff.mp here).1, by simp⟩

/-- Both tables have the same places. -/
structure Ready (v : values.SymbolValues) : Prop where
  small : Small (v.entries : List (List Std.U64))
  same : ∀ m : List (List Bool), v.maximum = some m → m.map List.length = (v.entries : List (List Std.U64)).map List.length

/-- The number that is stored for a symbol, if there is one. -/
def look (v : values.SymbolValues) (k : Key) : Option Std.U64 :=
  (at_ v.entries k).bind fun x => if x ≠ core.num.U64.MAX ∨ v.maximum.bind (at_ (T := Bool) · k) = some true then some x else none

theorem same_place {T U : Type} {t : List (List T)} {u : List (List U)} (h : t.map List.length = u.map List.length) (k : Key) :
    (at_ t k).isSome = (at_ u k).isSome := by
  have row := congrArg (·[k.1.val]?) h
  simp only [List.getElem?_map] at row
  unfold at_
  cases e : t[k.1.val]? <;> cases f : u[k.1.val]? <;> rw [e, f] at row <;> simp at row ⊢
  rw [Bool.eq_iff_iff]; simp [row]

theorem small_of {T U : Type} {t : List (List T)} {u : List (List U)} (h : t.map List.length = u.map List.length) (s : Small u) : Small t := by
  intro r mem
  have : r.length ∈ u.map List.length := h ▸ List.mem_map_of_mem mem
  obtain ⟨q, hq, e⟩ := List.mem_map.mp this
  exact e ▸ s q hq

/-- **`get` finds what is stored.** -/
theorem get_ok {v : values.SymbolValues} (ready : Ready v) (k : Key) : values.SymbolValues.get v k = ok (look v k) := by
  obtain ⟨o, i⟩ := k
  unfold look at_
  cases e : (v.entries : List (List Std.U64))[o.val]? with
  | none => simp [values.SymbolValues.get, bald_ragged_table.RaggedTable.get, core.option.Try.branch, core.option.FromResidual.from_residual, e]
  | some line =>
    have small := ready.small line (List.mem_of_getElem? e)
    cases f : line[i.val]? with
    | none =>
      simp [values.SymbolValues.get, bald_ragged_table.RaggedTable.get, core.option.Try.branch, core.option.FromResidual.from_residual, e, f, small,
        core.slice.Slice.get, core.slice.index.Usize.get]
    | some x =>
      by_cases big : x = core.num.U64.MAX
      · subst big
        cases m : v.maximum with
        | none =>
          simp [values.SymbolValues.get, bald_ragged_table.RaggedTable.get, core.option.Try.branch, e, f, small, m, core.slice.Slice.get,
            core.slice.index.Usize.get, core.option.Option.as_ref, core.option.Option.is_some_and, core.bool.Bool.then_some]
        | some marks =>
          have place := same_place (ready.same marks m) (o, i)
          simp only [at_, e, f, Option.bind_some, Option.isSome_some] at place
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp place
          obtain ⟨row, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
          have small' := small_of (ready.same marks m) ready.small row (List.mem_of_getElem? hr)
          have call : values.SymbolValues.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared2BoxRaggedTableBoolBool.call_once (o, i) marks = ok b := by
            simp [values.SymbolValues.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared2BoxRaggedTableBoolBool.call_once,
              bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index, hr, small', Slice.index_usize, hb]
          cases b <;>
            simp [values.SymbolValues.get, bald_ragged_table.RaggedTable.get, core.option.Try.branch, e, f, small, m, core.slice.Slice.get,
              core.slice.index.Usize.get, core.option.Option.as_ref, core.option.Option.is_some_and, core.bool.Bool.then_some, call, hr, hb]
      · have other : x.val ≠ Std.U64.rMax := fun h => big (UScalar.eq_of_val_eq (by simpa using h))
        simp [values.SymbolValues.get, bald_ragged_table.RaggedTable.get, core.option.Try.branch, e, f, small, big, other, core.slice.Slice.get,
          core.slice.index.Usize.get, core.bool.Bool.then_some]

/-- New marks are all unset, and there is one for each entry. -/
theorem marks_ok {t : List (List Std.U64)} {m : List (List Bool)} (small : Small t)
    (h : values.SymbolValues.insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxRaggedTableBool.call_once t () = ok m) :
    m = t.map fun r => List.replicate r.length false := by
  unfold values.SymbolValues.insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxRaggedTableBool.call_once bald_ragged_table.RaggedTable.iter
    bald_ragged_table.RaggedTable.row_count at h
  split at h
  next rows =>
    obtain ⟨xs, run, nums⟩ := Iterator.Yields.range 0#usize (.ofNatCore t.length (by scalar_tac))
    let row (n : Std.Usize) : Slice Std.U64 := if h : ((t[n.val]?).getD []).length ≤ Std.Usize.max then .from _ h else Slice.new _
    have one := Iterator.Yields.map
      (bald_ragged_table.RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice Std.U64) t row run (fun n mem => by
        have lt : n.val < t.length := by
          have := List.mem_map_of_mem (f := UScalar.val) mem
          rw [nums] at this
          simpa [List.mem_range'_1] using this
        have here : t[n.val]? = some t[n.val] := List.getElem?_eq_getElem lt
        have fits := small _ (List.mem_of_getElem? here)
        show bald_ragged_table.RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice.call_mut Std.U64 t n = _
        unfold bald_ragged_table.RaggedTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1Slice.call_mut bald_ragged_table.RaggedTable.row
        simp [here, fits, row])
    have two := Iterator.Yields.map values.SymbolValues.insert.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared2SliceU64Usize () Slice.len one
      (fun _ _ => rfl)
    obtain ⟨m1, h1, h⟩ := bound h
    obtain ⟨n1, count, h1⟩ := bound h1
    cases ok_inj count
    cases ok_inj h1
    obtain ⟨m2, h2, h⟩ := bound h
    cases ok_inj h2
    unfold bald_ragged_table.RaggedTable.filled at h
    obtain ⟨it, into, h⟩ := bound h
    cases ok_inj into
    obtain ⟨sizes, all, h⟩ := bound h
    have all := ok_inj ((two.contents []).symm.trans all)
    rw [← ok_inj h, ← all]
    simp only [List.reverse_nil, List.nil_append, List.map_map]
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_map]
    have num : (xs[n]?).map UScalar.val = (List.range' 0 t.length)[n]? := by
      rw [← List.getElem?_map, nums]; simp
    by_cases lt : n < t.length
    · rw [List.getElem?_range' (by simpa using lt)] at num
      obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp num
      have e : u.val = n := by simpa using e
      have fits := small _ (List.getElem_mem lt)
      simp [hu, row, e, lt, fits]
    · have over : (List.range' 0 t.length)[n]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lt)
      rw [over] at num
      have none_ : xs[n]? = none := Option.map_eq_none_iff.mp num
      rw [none_, List.getElem?_eq_none (Nat.le_of_not_lt lt)]; rfl
  · simp at h

theorem marks_at (t : List (List Std.U64)) (k : Key) : at_ (t.map fun r => List.replicate r.length false) k = (at_ t k).map fun _ => false := by
  unfold at_
  rw [List.getElem?_map]
  cases t[k.1.val]? with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_replicate]
    by_cases lt : k.2.val < r.length <;> simp [lt]

/-- **A symbol gets its number, and the others keep theirs.** -/
theorem insert_ok {v : values.SymbolValues} (ready : Ready v) (k : Key) (x : Std.U64) :
    Gives (values.SymbolValues.insert v k x) fun r => Ready r.2 ∧ look r.2 k = some x ∧ ∀ q, q ≠ k → look r.2 q = look v q := by
  obtain ⟨o, i⟩ := k
  unfold values.SymbolValues.insert
  refine Gives.step fun ⟨s, back⟩ row => Gives.step fun ⟨old, set⟩ took => ?_
  obtain ⟨line, there, is_, put⟩ := change (k := (o, i)) row
  obtain ⟨was, sets⟩ := entry took
  rw [is_] at was
  have lt := (List.getElem?_eq_some_iff.mp was).1
  obtain ⟨here, others, lengths⟩ := put x (set x) (by rw [sets, is_]) lt
  have small := small_of lengths ready.small
  have old_ : at_ (v.entries : List (List Std.U64)) (o, i) = some old := by simp [at_, there, was]
  -- What the marks are after the first look at them.
  refine Gives.step fun ⟨marks, present⟩ first => ?_
  have first : (marks = none ↔ v.maximum = none) ∧ ∀ m : List (List Bool), marks = some m →
      m.map List.length = (v.entries : List (List Std.U64)).map List.length ∧
      (∀ q, q ≠ (o, i) → v.maximum.bind (at_ (T := Bool) · q) = at_ m q) := by
    split at first
    · have first := (by simpa using first : v.maximum = marks ∧ true = present)
      obtain ⟨rfl, _⟩ := first
      exact ⟨Iff.rfl, fun m hm => ⟨ready.same m hm, fun q _ => by rw [hm]; rfl⟩⟩
    · cases e : v.maximum with
      | none =>
        rw [e] at first
        have : marks = none := by
          obtain ⟨⟨o1, back1⟩, h1, first⟩ := bound first
          obtain ⟨⟨b, o2⟩, h2, first⟩ := bound first
          have h1 := (by simpa [core.option.Option.as_mut] using h1 : none = o1 ∧ _ = back1)
          obtain ⟨rfl, rfl⟩ := h1
          have h2 := (by simpa [core.option.Option.is_some_and_mut, core.option.Option.map_or_mut] using h2 : false = b ∧ none = o2)
          obtain ⟨rfl, rfl⟩ := h2
          have first := (by simpa using first : _ = marks ∧ _)
          simpa using first.1.symm
        subst this
        exact ⟨by simp, nofun⟩
      | some m0 =>
        rw [e] at first
        obtain ⟨⟨o1, back0⟩, h1, first⟩ := bound first
        have h1 := (by simpa [core.option.Option.as_mut] using h1 : some m0 = o1 ∧ _ = back0)
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨⟨b, o2⟩, called, first⟩ := bound first
        simp only [core.option.Option.is_some_and_mut, core.option.Option.map_or_mut_some] at called
        obtain ⟨⟨b', m1⟩, called, eq⟩ := bound called
        change (do
          let (s, back) ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut m0 o
          let (b, set) ← Slice.index_mut_usize s i
          let (b1, b2) := core.mem.replace b false
          ok (b1, back (set b2))) = _ at called
        obtain ⟨⟨s1, back1⟩, row1, called⟩ := bound called
        obtain ⟨⟨b1, set1⟩, took1, called⟩ := bound called
        obtain ⟨line1, there1, is1, put1⟩ := change (k := (o, i)) row1
        obtain ⟨was1, sets1⟩ := entry took1
        rw [is1] at was1
        obtain ⟨_, others1, lengths1⟩ := put1 false (set1 false) (by rw [sets1, is1]) (List.getElem?_eq_some_iff.mp was1).1
        have called := (by simpa [core.mem.replace] using called : b1 = b' ∧ back1 (set1 false) = m1)
        obtain ⟨rfl, rfl⟩ := called
        have eq := (by simpa using eq : b1 = b ∧ some _ = o2)
        obtain ⟨rfl, rfl⟩ := eq
        have first := (by simpa using first : some _ = marks ∧ b1 = present)
        obtain ⟨rfl, _⟩ := first
        refine ⟨by simp, fun m hm => ?_⟩
        cases hm
        exact ⟨lengths1.trans (ready.same m0 e), fun q ne => (others1 q ne).symm⟩
  obtain ⟨none_, first⟩ := first
  refine Gives.step fun ⟨rt, marks1⟩ second => Gives.step fun answer _ => Gives.ret ?_
  -- The marks at the end: that of this symbol is set if it has the largest number.
  have second : rt = back (set x) ∧ (∀ m : List (List Bool), marks1 = some m → m.map List.length = (v.entries : List (List Std.U64)).map List.length) ∧
      (x = core.num.U64.MAX → marks1.bind (at_ (T := Bool) · (o, i)) = some true) ∧
      ∀ q, q ≠ (o, i) → (marks1.bind (at_ (T := Bool) · q) = some true ↔ v.maximum.bind (at_ (T := Bool) · q) = some true) := by
    split at second
    next big =>
      obtain ⟨⟨m, back2⟩, got_, second⟩ := bound second
      obtain ⟨⟨s2, back3⟩, row2, second⟩ := bound second
      obtain ⟨s3, up, second⟩ := bound second
      have second := (by simpa using second : _ = rt ∧ _ = marks1)
      obtain ⟨rfl, rfl⟩ := second
      obtain ⟨line2, there2, is2, put2⟩ := change (k := (o, i)) row2
      obtain ⟨lt2, up⟩ := updated up
      obtain ⟨here2, others2, lengths2⟩ := put2 true s3 (by rw [up, is2]) (is2 ▸ lt2)
      -- They were there, or are new.
      have m_ : m.map List.length = (v.entries : List (List Std.U64)).map List.length ∧ back2 = some ∧
          ∀ q, q ≠ (o, i) → (at_ m q = some true ↔ v.maximum.bind (at_ (T := Bool) · q) = some true) := by
        unfold core.option.Option.get_or_insert_with at got_
        cases marks with
        | some m0 =>
          have got_ := (by simpa using got_ : m0 = m ∧ some = back2)
          obtain ⟨rfl, rfl⟩ := got_
          obtain ⟨a, b⟩ := first m0 rfl
          exact ⟨a, rfl, fun q ne => by rw [b q ne]⟩
        | none =>
          obtain ⟨m0, made, got_⟩ := bound got_
          have got_ := (by simpa using got_ : m0 = m ∧ some = back2)
          obtain ⟨rfl, rfl⟩ := got_
          have made := marks_ok small made
          subst made
          refine ⟨by rw [← lengths]; simp [Function.comp_def], rfl, fun q ne => ?_⟩
          rw [marks_at, none_.mp rfl]
          cases at_ (T := Std.U64) (back (set x)) q <;> simp
      obtain ⟨a, rfl, b⟩ := m_
      refine ⟨rfl, fun m' e => ?_, fun _ => here2, fun q ne => ?_⟩
      · cases e; exact lengths2.trans a
      · rw [← b q ne, ← others2 q ne]; rfl
    next small_ =>
      have second := (by simpa using second : _ = rt ∧ marks = marks1)
      obtain ⟨rfl, rfl⟩ := second
      refine ⟨rfl, fun m e => (first m e).1, fun e => absurd e small_, fun q ne => ?_⟩
      cases marks with
      | none => rw [none_.mp rfl]
      | some m => rw [(first m rfl).2 q ne]; rfl
  obtain ⟨rfl, same, mark, rest⟩ := second
  refine ⟨⟨small, fun m e => (same m e).trans lengths.symm⟩, ?_, fun q ne => ?_⟩
  · unfold look
    simp only [here, Option.bind_some]
    rw [ite_eq_left]
    by_cases big : x = core.num.U64.MAX
    · exact .inr (mark big)
    · exact .inl big
  · unfold look
    simp only [others q ne]
    cases at_ (T := Std.U64) v.entries q with
    | none => rfl
    | some y => simp only [Option.bind_some, rest q ne]

#print axioms get_ok
#print axioms insert_ok
end WasmSymbolMap
