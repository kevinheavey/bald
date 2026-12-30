import WasmRun
import ParLaws
import WasmStrings

/-! The strings of an input: where `find` cuts it, and what `unique` numbers. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_strings
namespace MergeStrings
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun

abbrev Text := List Std.U8

/-- Strings with a zero after each. -/
def joined (ts : List Text) : List Std.U8 := (ts.map (· ++ [0#u8])).flatten

/-- These bytes are these strings, and no string has a zero inside. -/
structure Split (bytes : List Std.U8) (ts : List Text) : Prop where
  all : bytes = joined ts
  whole : ∀ t ∈ ts, 0#u8 ∉ t

theorem joined_append (xs ys : List Text) : joined (xs ++ ys) = joined xs ++ joined ys := by simp [joined]

theorem Split.append {a b : List Std.U8} {xs ys : List Text} (h : Split a xs) (k : Split b ys) : Split (a ++ b) (xs ++ ys) :=
  ⟨by rw [joined_append, h.all, k.all], fun t mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.whole t mem
    · exact k.whole t mem⟩

theorem first_zero : ∀ {x y r r' : List Std.U8}, 0#u8 ∉ x → 0#u8 ∉ y → x ++ 0#u8 :: r = y ++ 0#u8 :: r' → x = y ∧ r = r'
  | [], [], _, _, _, _, e => ⟨rfl, (List.cons.inj e).2⟩
  | [], b :: y, _, _, _, no, e => absurd ((List.cons.inj e).1 ▸ List.mem_cons_self) no
  | a :: x, [], _, _, no, _, e => absurd ((List.cons.inj e).1 ▸ List.mem_cons_self) no
  | a :: x, b :: y, _, _, h, k, e => by
    have both := List.cons.inj e
    have rest := first_zero (fun m => h (List.mem_cons_of_mem _ m)) (fun m => k (List.mem_cons_of_mem _ m)) both.2
    exact ⟨by rw [both.1, rest.1], rest.2⟩

/-- Bytes are strings in one way only. -/
theorem Split.unique : ∀ {xs ys : List Text} {b : List Std.U8}, Split b xs → Split b ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, h, k => by have := h.all.symm.trans k.all; simp [joined] at this
  | x :: xs, [], _, h, k => by have := h.all.symm.trans k.all; simp [joined] at this
  | x :: xs, y :: ys, _, h, k => by
    have same : x ++ 0#u8 :: joined xs = y ++ 0#u8 :: joined ys := by simpa [joined] using h.all.symm.trans k.all
    obtain ⟨rfl, rest⟩ := first_zero (h.whole x List.mem_cons_self) (k.whole y List.mem_cons_self) same
    rw [Split.unique (b := joined xs) ⟨rfl, fun t m => h.whole t (List.mem_cons_of_mem _ m)⟩ ⟨rest, fun t m => k.whole t (List.mem_cons_of_mem _ m)⟩]

theorem nul_ok {s : Slice Std.U8} {r} (h : bald_input_name.find_nul s = ok r) {n : Std.Usize} (is : r = some n) :
    n.val < s.val.length ∧ s.val[n.val]? = some 0#u8 ∧ 0#u8 ∉ s.val.take n.val := by
  unfold bald_input_name.find_nul at h
  have := same h
  rw [is] at this
  obtain ⟨i, found, is⟩ := Option.map_eq_some_iff.mp this
  obtain ⟨lt, zero, before⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have cap := s.property
  have : n.val = i := by rw [← is]; show min i _ = i; omega
  rw [this]
  refine ⟨lt, by rw [List.getElem?_eq_getElem lt]; simpa using zero, fun mem => ?_⟩
  obtain ⟨j, small, at_⟩ := List.mem_iff_getElem.mp mem
  simp only [List.length_take] at small
  exact absurd (by simpa using at_) (by simpa using before j (by omega))

/-- The items whose tag is `s`. -/
def select {α : Type} (s : Nat) (tags : List Nat) (xs : List α) : List α := ((tags.zip xs).filter (·.1 = s)).map (·.2)

theorem select_snoc {α : Type} (s : Nat) {tags : List Nat} {xs : List α} (same : tags.length = xs.length) (t : Nat) (x : α) :
    select s (tags ++ [t]) (xs ++ [x]) = select s tags xs ++ (if t = s then [x] else []) := by
  unfold select
  rw [List.zip_append same, List.filter_append, List.map_append]
  by_cases e : t = s <;> simp [e]

theorem select_cons {α : Type} (s t : Nat) (tags : List Nat) (x : α) (xs : List α) :
    select s (t :: tags) (x :: xs) = (if t = s then [x] else []) ++ select s tags xs := by
  unfold select
  by_cases e : t = s <;> simp [e]

/-- Where each string starts. -/
def starts (a : Nat) : List Text → List Nat
  | [] => []
  | t :: ts => a :: starts (a+t.length+1) ts

theorem starts_append (a : Nat) (xs ys : List Text) : starts a (xs ++ ys) = starts a xs ++ starts (a+(joined xs).length) ys := by
  induction xs generalizing a with
  | nil => simp [starts, joined]
  | cons t ts ih =>
    have : a+t.length+1+(joined ts).length = a+(joined (t :: ts)).length := by simp [joined]; omega
    rw [List.cons_append, starts, starts, ih, List.cons_append, this]

theorem from_ok {s r : Slice Std.U8} {a : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨a⟩ = ok r) : r.val = s.val.drop a.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _ at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · rw [← same h]; simp [Slice.drop]
  · simp at h

theorem to_ok {s r : Slice Std.U8} {b : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨b⟩ = ok r) : r.val = s.val.take b.val := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = _ at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · rw [← same h]; simp [List.slice]
  · simp at h

theorem index_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  change Slice.index_usize v.slice i = _ at h
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · next e => rw [← same h]; exact e

theorem expected {α : Type} {o : Option α} {m : Str} {x : α} (h : core.option.Option.expect o m = ok x) : o = some x := by
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some y => simpa [core.option.Option.expect] using h

theorem lent {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  unbind h with y, h1
  cases same h
  unfold alloc.vec.Vec.index_usize at h1
  split at h1
  · simp at h1
  · next e => cases same h1; exact ⟨e, fun y => by simp⟩

/-- The strings of one shard. -/
def texts (row : alloc.vec.Vec (Std.U64 × Slice Std.U8)) : List Text := row.val.map (·.2.val)

/-- **How `find` cuts a batch:** all its strings in order, each in the list of its shard. -/
theorem find_loop_ok {batch : merge.Batch} {i : Std.U64} {shards : Std.Usize} (few : shards.val ≤ 256)
    (fits : i.val+batch.bytes.val.length ≤ Std.Usize.max) (n : Nat) :
    ∀ {v v' : alloc.vec.Vec (Std.U64 × Std.U64)} {rows rows' : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × Slice Std.U8))} {at_ : Std.Usize},
      batch.bytes.val.length-at_.val = n → rows.val.length = shards.val → merge.find_loop batch i shards v rows at_ = ok (v', rows') →
      ∃ (ts : List Text) (new : List (Std.U64 × Std.U64)), Split (batch.bytes.val.drop at_.val) ts ∧ v'.val = v.val ++ new ∧
        new.map (·.1.val) = starts (i.val+at_.val) ts ∧ (∀ x ∈ new, x.2.val < shards.val) ∧ rows'.val.length = shards.val ∧
        ∀ (s : Nat) (r : alloc.vec.Vec (Std.U64 × Slice Std.U8)), rows.val[s]? = some r → ∃ r', rows'.val[s]? = some r' ∧
          texts r' = texts r ++ select s (new.map (·.2.val)) ts := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro v v' rows rows' at_ size wide run
  unfold merge.find_loop at run
  rw [unroll] at run
  unbind run with x, hx
  unfold merge.find_loop.body at hx
  dsimp only at hx
  split at hx
  rotate_left
  · next more =>
    have more : batch.bytes.val.length ≤ at_.val := by scalar_tac
    cases same hx
    cases same run
    refine ⟨[], [], ⟨by rw [List.drop_eq_nil_of_le more]; rfl, by simp⟩, by simp, rfl, by simp, wide, fun s r h => ⟨r, h, by simp [select]⟩⟩
  next more =>
  have more : at_.val < batch.bytes.val.length := by scalar_tac
  unbind hx with rest, h1
  unbind hx with o, h2
  unbind hx with i2, h3
  unbind hx with string, h4
  unbind hx with hash, h5
  unbind hx with i3, h6
  unbind hx with i4, h7
  unbind hx with shard, h8
  unbind hx with i5, h9
  unbind hx with i6, h10
  unbind hx with i7, h11
  unbind hx with v2, h12
  unbind hx with ⟨v3, back⟩, h13
  simp only [uncurry_apply_pair] at hx
  unbind hx with v4, h14
  unbind hx with i9, h15
  unbind hx with at1, h16
  cases same hx
  have rest_ := from_ok h1
  obtain ⟨lt, zero, clean⟩ := nul_ok h2 (expected h3)
  have string_ := to_ok h4
  have shard_ : shard.val < shards.val := by
    by_cases none_ : shards.val = 0
    · exfalso
      rw [show shards = 0#usize from UScalar.eq_of_val_eq none_] at h8
      change UScalar.rem _ _ = _ at h8
      unfold UScalar.rem at h8
      simp at h8
    · obtain ⟨z, run8, z_⟩ := Straight.result (UScalar.rem_spec i4 none_)
      cases same (run8.symm.trans h8)
      rw [z_]; exact Nat.mod_lt _ (by omega)
  have cap : Std.Usize.max ≤ Std.U64.max := by
    rcases System.Platform.numBits_eq with w | w <;> simp [Std.Usize.max, Std.U64.max, Std.Usize.numBits, Std.U64.numBits, w]
  have i5_ : i5.val = at_.val := by rw [lifted h9]; scalar_tac
  have i6_ := plus64 (by first | exact .inl h10 | exact .inr h10) (by omega)
  have i7_ : i7.val = shard.val := by rw [lifted h11]; scalar_tac
  obtain ⟨old, back_⟩ := lent h13
  have grown := pushed h14
  have long : string.val.length = i2.val := by rw [string_, List.length_take]; omega
  have i9_ : i9.val = i2.val+1 := by
    have capr := rest.property
    have := plus (by first | exact .inl h15 | exact .inr h15) (by show string.val.length+1 ≤ _; omega)
    rw [this]; show string.val.length+1 = _; rw [long]
  have size_ : rest.val.length = batch.bytes.val.length-at_.val := by rw [rest_, List.length_drop]
  have at1_ := plus (by first | exact .inl h16 | exact .inr h16) (by omega)
  have wide' : (back v4).val.length = shards.val := by rw [back_, List.length_set, wide]
  obtain ⟨ts, new, split, more_, first, small, length, each⟩ := ih (batch.bytes.val.length-at1.val) (by omega) rfl wide' run
  have here : batch.bytes.val.drop at_.val = (string.val ++ [0#u8]) ++ batch.bytes.val.drop at1.val := by
    rw [at1_, i9_, ← List.drop_drop, ← rest_, string_]
    conv_lhs => rw [← List.take_append_drop (i2.val+1) rest.val, List.take_add_one, zero]
    rfl
  refine ⟨string.val :: ts, (i6, i7) :: new, ⟨by rw [here, split.all]; simp [joined], ?_⟩, by rw [more_, pushed h12]; simp, ?_, ?_, length, ?_⟩
  · intro t mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [string_]; exact clean
    · exact split.whole t mem
  · rw [List.map_cons, first, starts, i6_, i5_, at1_, i9_, long]
    congr 2; omega
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [i7_]; exact shard_
    · exact small x mem
  · intro s r is
    rw [back_] at each
    by_cases e : shard.val = s
    · subst e
      cases old.symm.trans is
      obtain ⟨r', one, two⟩ := each shard.val v4 (by rw [List.getElem?_set_self (by omega)])
      refine ⟨r', one, ?_⟩
      rw [two, List.map_cons, select_cons, i7_, ite_eq_left rfl]
      simp [texts, grown]
    · obtain ⟨r', one, two⟩ := each s r (by rw [List.getElem?_set_ne e]; exact is)
      refine ⟨r', one, ?_⟩
      rw [two, List.map_cons, select_cons, i7_, ite_eq_right e]
      rfl

theorem find_ok {batch : merge.Batch} {shards : Std.Usize} {found : merge.Found} (few : shards.val ≤ 256)
    (fits : batch.start.val+batch.bytes.val.length ≤ Std.Usize.max) (run : merge.find batch shards = ok found) :
    ∃ ts, Split batch.bytes.val ts ∧ found.strings.val.map (·.1.val) = starts batch.start.val ts ∧ (∀ x ∈ found.strings.val, x.2.val < shards.val) ∧
      found.shards.val.length = shards.val ∧
      ∀ (s : Nat) (r : alloc.vec.Vec (Std.U64 × Slice Std.U8)), found.shards.val[s]? = some r → texts r = select s (found.strings.val.map (·.2.val)) ts := by
  unfold merge.find at run
  unbind run with rows, h1
  unbind run with ⟨v, rows'⟩, h2
  cases same run
  have rows_ : rows.val = List.replicate shards.val (alloc.vec.Vec.new (Std.U64 × Slice Std.U8)) := by
    obtain ⟨w, run1, is, -⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneallocvecVec
      (core.clone.CloneTuple2 core.clone.CloneU64 (Shared0T.Insts.CoreCloneClone (Slice Std.U8)))) (alloc.vec.Vec.new (Std.U64 × Slice Std.U8)) shards (by
        change alloc.vec.CloneVec.clone _ _ = _
        unfold alloc.vec.CloneVec.clone
        obtain ⟨t, run2, is⟩ := Straight.result (Slice.clone_spec (clone := (core.clone.CloneTuple2 core.clone.CloneU64
          (Shared0T.Insts.CoreCloneClone (Slice Std.U8))).clone) (s := (alloc.vec.Vec.new (Std.U64 × Slice Std.U8)).slice) (fun x mem => by
            rw [show (alloc.vec.Vec.new (Std.U64 × Slice Std.U8)).slice.val = [] from Slice.from_val _ _] at mem; cases mem))
        rw [run2, bind_tc_ok, ← is]))
    rw [← same (run1.symm.trans h1), is]
  obtain ⟨ts, new, split, more, first, small, length, each⟩ := find_loop_ok few fits _ rfl (by rw [rows_]; simp) h2
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  have more : v.val = new := by rw [more]; simp
  subst more
  rw [zero, List.drop_zero] at split
  refine ⟨ts, split, first, small, length, fun s r is => ?_⟩
  have lt : s < shards.val := by rw [← length]; exact (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨r', one, two⟩ := each s (alloc.vec.Vec.new _) (by rw [rows_]; simp [lt])
  cases one.symm.trans is
  rw [two]; simp [texts]

/-! ### Distinct strings -/

/-- Number `id` of these strings is `t`. -/
def Names (strings : List (Slice Std.U8)) (id : Std.U32) (t : Text) : Prop := ∃ s, strings[id.val]? = some s ∧ s.val = t

theorem Names.grow {strings more : List (Slice Std.U8)} {id t} (h : Names strings id t) : Names (strings ++ more) id t := by
  obtain ⟨s, at_, is⟩ := h
  exact ⟨s, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_, is⟩

abbrev Rows := List (Std.U64 × Std.U32)

/-- An entry that a table finds passes the test. -/
theorem found_ok {T T2 : Type} {fn : core.ops.function.FnMut T2 T Bool} {f : T2} (keeps : ∀ x b f', fn.call_mut f x = ok (b, f') → f' = f) :
    ∀ {rows before l r : List T} {x : T}, hashbrown_1.table.HashTable.entry.split fn before rows f = ok (some (l, x, r)) →
      fn.call_mut f x = ok (true, f) := by
  intro rows
  induction rows with
  | nil => intro before l r x h; rw [hashbrown_1.table.HashTable.entry.split.eq_def] at h; cases same h
  | cons y rows ih =>
    intro before l r x h
    rw [hashbrown_1.table.HashTable.entry.split.eq_def] at h
    dsimp only at h
    unbind h with ⟨hit, f'⟩, h1
    simp only [uncurry_apply_pair] at h
    cases keeps _ _ _ h1
    split at h
    · next yes => cases same h; subst yes; exact h1
    · exact ih h

/-- So it is that string. -/
theorem split_ok {hash : Std.U64} {strings : alloc.vec.Vec (Slice Std.U8)} {string : Slice Std.U8} {rows before l r : Rows} {x}
    (h : hashbrown_1.table.HashTable.entry.split merge.number.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU64U32Bool before rows
      ((hash, strings, string) : merge.number.closure) = ok (some (l, x, r))) : Names strings.val x.2 string.val := by
  have h1 := found_ok (fun x b f' h => by
    change merge.number.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU64U32Bool.call_mut _ _ = _ at h
    unfold merge.number.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU64U32Bool.call_mut at h
    unbind h with b, h2
    cases same h
    rfl) h
  change merge.number.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU64U32Bool.call_mut _ _ = _ at h1
  unfold merge.number.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU64U32Bool.call_mut at h1
  unbind h1 with b, h2
  cases same h1
  obtain ⟨other, id⟩ := x
  unfold merge.number.closure.Insts.CoreOpsFunctionFnTupleShared8PairU64U32Bool.call at h2
  simp only [uncurry_apply_pair] at h2
  split at h2
  rotate_left
  · cases same h2
  unbind h2 with i1, h3
  unbind h2 with s1, h4
  rw [core.slice.cmp.PartialEqSlice.eq_u8] at h2
  have equal := eq_of_beq (same h2)
  have at_ := index_at h4
  have i1_ : i1.val = id.val := by rw [lifted h3]; scalar_tac
  rw [i1_] at at_
  exact ⟨s1, at_, List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) equal⟩

/-- **`number` gives each string of a batch the number of an equal one.** What it adds to the list is from the batch. -/
theorem number_ok : ∀ (xs : List (Std.U64 × Slice Std.U8)) {iter : core.slice.iter.Iter (Std.U64 × Slice Std.U8)}
    {table table' : Rows} {strings strings' : alloc.vec.Vec (Slice Std.U8)} {ids ids' : alloc.vec.Vec Std.U32},
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter xs → merge.number_loop iter table strings ids = ok (ids', strings', table') →
    ∃ new more, ids'.val = ids.val ++ new ∧ strings'.val = strings.val ++ more ∧
      List.Forall₂ (fun id x => Names strings'.val id x.2.val) new xs ∧ ∀ s ∈ more, ∃ x ∈ xs, x.2 = s := by
  intro xs
  induction xs with
  | nil =>
    intro iter table table' strings strings' ids ids' yields run
    cases yields with | nil stop =>
    unfold merge.number_loop at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.number_loop.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨[], [], by simp, by simp, .nil, by simp⟩
  | cons x xs ih =>
    intro iter table table' strings strings' ids ids' yields run
    cases yields with | cons next_ yields =>
    unfold merge.number_loop at run
    rw [unroll] at run
    unbind run with w, hx
    unfold merge.number_loop.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at hx
    obtain ⟨hash, string⟩ := x
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨entry, back⟩, h1
    simp only [uncurry_apply_pair] at hx
    unbind hx with r, h2
    unbind hx with new_, h3
    unbind hx with ⟨oe, back'⟩, h4
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨h', id⟩, h5
    simp only [uncurry_apply_pair] at hx
    unbind hx with strings1, h6
    unbind hx with ids1, h7
    cases same hx
    have new_is : new_.val = strings.val.length := by
      rcases WasmRun.small h2 with ⟨y, rfl, is⟩ | rfl
      · cases same h3; exact is
      · simp [core.result.Result.expect] at h3
    have one : ∃ more, strings1.val = strings.val ++ more ∧ Names strings1.val id string.val ∧ ∀ s ∈ more, s = string := by
      unfold hashbrown_1.table.HashTable.entry at h1
      unbind h1 with found, h8
      cases found with
      | some e =>
        obtain ⟨l, x, r'⟩ := e
        cases same h1
        unfold hashbrown_1.table.Entry.or_insert at h4
        cases same h4
        unfold hashbrown_1.table.OccupiedEntry.get at h5
        cases same h5
        have named := split_ok h8
        obtain ⟨s, at_, is⟩ := named
        have lt : id.val < strings.val.length := (List.getElem?_eq_some_iff.mp at_).1
        split at h6
        · next e => rw [← e] at new_is; omega
        · cases same h6
          exact ⟨[], by simp, ⟨s, at_, is⟩, by simp⟩
      | none =>
        cases same h1
        unfold hashbrown_1.table.Entry.or_insert at h4
        cases same h4
        unfold hashbrown_1.table.OccupiedEntry.get at h5
        cases same h5
        rw [ite_eq_left rfl] at h6
        refine ⟨[string], pushed h6, ⟨string, ?_, rfl⟩, by simp⟩
        rw [pushed h6, new_is]; simp
    obtain ⟨more, grown, named, own⟩ := one
    obtain ⟨news, mores, a, b, c, d⟩ := ih yields run
    refine ⟨id :: news, more ++ mores, by rw [a, pushed h7]; simp, by rw [b, grown]; simp, .cons ?_ c, fun s mem => ?_⟩
    · rw [b]; exact named.grow
    · rcases List.mem_append.mp mem with mem | mem
      · exact ⟨_, List.mem_cons_self, (own s mem).symm⟩
      · obtain ⟨x, xm, is⟩ := d s mem
        exact ⟨x, List.mem_cons_of_mem _ xm, is⟩

/-- **`unique` does so for every batch,** with one list of strings. -/
theorem unique_loop_ok {I T F : Type} {it : core.iter.traits.iterator.Iterator I T} {fn : core.ops.function.FnMut F T (Slice (Std.U64 × Slice Std.U8))} {f : F}
    (keeps : ∀ x y f', fn.call_mut f x = ok (y, f') → f' = f) : ∀ (bs : List T) {iter : I} {table : Rows} {strings strings' : alloc.vec.Vec (Slice Std.U8)}
      {ids ids' : alloc.vec.Vec (alloc.vec.Vec Std.U32)}, it.Yields iter bs →
        merge.unique_loop (core.iter.traits.iterator.IteratorMap it fn) ⟨iter, f⟩ table strings ids = ok (strings', ids') →
      ∃ new more, ids'.val = ids.val ++ new ∧ strings'.val = strings.val ++ more ∧
        List.Forall₂ (fun (row : alloc.vec.Vec Std.U32) (x : T) => ∃ b, fn.call_mut f x = ok (b, f) ∧
          List.Forall₂ (fun id x => Names strings'.val id x.2.val) row.val b.val) new bs ∧
        ∀ s ∈ more, ∃ x ∈ bs, ∃ b, fn.call_mut f x = ok (b, f) ∧ ∃ y ∈ b.val, y.2 = s := by
  intro bs
  induction bs with
  | nil =>
    intro iter table strings strings' ids ids' yields run
    cases yields with | nil stop =>
    unfold merge.unique_loop at run
    rw [unroll] at run
    unbind run with x, hx
    unfold merge.unique_loop.body at hx
    dsimp only at hx
    rw [show core.iter.adapters.map.Map.next it fn ⟨iter, f⟩ = ok (none, ⟨_, f⟩) from by
      unfold core.iter.adapters.map.Map.next
      rw [stop, bind_ok]; rfl, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨[], [], by simp, by simp, .nil, by simp⟩
  | cons b bs ih =>
    intro iter table strings strings' ids ids' yields run
    cases yields with | cons next_ yields =>
    unfold merge.unique_loop at run
    rw [unroll] at run
    unbind run with w, hx
    unfold merge.unique_loop.body at hx
    dsimp only at hx
    unbind hx with ⟨o, iter1⟩, h0
    change core.iter.adapters.map.Map.next it fn _ = _ at h0
    unfold core.iter.adapters.map.Map.next at h0
    rw [next_, bind_ok] at h0
    simp only [uncurry_apply_pair] at h0
    unbind h0 with ⟨batch, f'⟩, called
    cases keeps _ _ _ called
    cases same h0
    simp only [uncurry_apply_pair] at hx
    unbind hx with ⟨v, strings1, table1⟩, h1
    simp only [uncurry_apply_pair] at hx
    unbind hx with ids1, h2
    cases same hx
    unfold merge.number at h1
    dsimp only at h1
    unbind h1 with it1, h3
    change (ok _ : Result _) = _ at h3
    cases same h3
    obtain ⟨new, more, a, b', c, own⟩ := number_ok batch.val (by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice batch 0) h1
    obtain ⟨news, mores, d, e, f, g⟩ := ih yields run
    refine ⟨v :: news, more ++ mores, by rw [d, pushed h2]; simp, by rw [e, b']; simp, .cons ⟨batch, called, ?_⟩ f, fun s mem => ?_⟩
    · have a : v.val = new := by rw [a]; simp [alloc.vec.Vec.with_capacity]
      rw [a, e]
      exact c.imp fun id x h => h.grow
    · rcases List.mem_append.mp mem with mem | mem
      · exact ⟨b, List.mem_cons_self, batch, called, own s mem⟩
      · obtain ⟨x, xm, rest⟩ := g s mem
        exact ⟨x, List.mem_cons_of_mem _ xm, rest⟩

/-- **All about one shard:** its distinct strings, and for each batch the numbers of its strings. -/
theorem shard_ok {found : alloc.vec.Vec merge.Found} {shard : Std.Usize} {strings ids}
    (run : merge.merge.closure_1.Insts.CoreOpsFunctionFnTupleUsizePairVecShared3SliceU8VecVecU32.call found shard = ok (strings, ids)) :
    List.Forall₂ (fun (row : alloc.vec.Vec Std.U32) (f : merge.Found) => ∃ r, f.shards.val[shard.val]? = some r ∧
      List.Forall₂ (Names strings.val) row.val (texts r)) ids.val found.val ∧
    ∀ s ∈ strings.val, ∃ f ∈ found.val, ∃ r, f.shards.val[shard.val]? = some r ∧ s.val ∈ texts r := by
  unfold merge.merge.closure_1.Insts.CoreOpsFunctionFnTupleUsizePairVecShared3SliceU8VecVecU32.call at run
  dsimp only at run
  unbind run with it, h1
  unbind run with m, h2
  change (ok _ : Result _) = _ at h1
  cases same h1
  change (ok _ : Result _) = _ at h2
  cases same h2
  unfold merge.unique at run
  unbind run with table, h3
  obtain ⟨new, more', a, all_, c, own⟩ := unique_loop_ok (fun x y f' h => by
    change merge.merge.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6FoundShared8SlicePairU64Shared9SliceU8.call_mut _ _ = _ at h
    unfold merge.merge.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6FoundShared8SlicePairU64Shared9SliceU8.call_mut at h
    unbind h with v, h5
    unbind h with s, h6
    cases same h
    rfl) found.val (by
      have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref found) 0
      rwa [List.drop_zero, show (alloc.vec.Vec.deref found).val = found.val from Slice.from_val _ _] at this) run
  have a : ids.val = new := by rw [a]; simp [alloc.vec.Vec.with_capacity]
  -- What the closure reads: the strings of this shard.
  have read : ∀ (f : merge.Found) b f', merge.merge.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6FoundShared8SlicePairU64Shared9SliceU8.call_mut shard f = ok (b, f') →
      ∃ v, f.shards.val[shard.val]? = some v ∧ b.val = v.val := by
    intro f b f' called
    unfold merge.merge.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6FoundShared8SlicePairU64Shared9SliceU8.call_mut at called
    unbind called with v, h5
    unbind called with s, h6
    cases same called
    exact ⟨v, index_at h5, by rw [← same h6]; exact Slice.from_val _ _⟩
  constructor
  rotate_left
  · intro s mem
    rw [all_] at mem
    obtain ⟨f, fm, b, called, y, ym, rfl⟩ := own s (by simpa using mem)
    obtain ⟨v, at_, is⟩ := read f b _ called
    exact ⟨f, fm, v, at_, List.mem_map.mpr ⟨y, is ▸ ym, rfl⟩⟩
  rw [a]
  refine c.imp fun row f h => ?_
  obtain ⟨b, called, names⟩ := h
  change merge.merge.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6FoundShared8SlicePairU64Shared9SliceU8.call_mut _ _ = _ at called
  unfold merge.merge.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6FoundShared8SlicePairU64Shared9SliceU8.call_mut at called
  unbind called with v, h5
  unbind called with s, h6
  cases same called
  refine ⟨v, index_at h5, ?_⟩
  have : b.val = v.val := by rw [← same h6]; exact Slice.from_val _ _
  rw [this] at names
  unfold texts
  exact List.forall₂_map_right_iff.mpr names

#print axioms find_ok
#print axioms number_ok

end MergeStrings
