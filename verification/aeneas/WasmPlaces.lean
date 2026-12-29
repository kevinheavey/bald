import WasmImportNames
import PartialLoop
import WasmCut
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

/-! Numbers that are places in a list: `intern` finds or appends an item, and `arrange` moves the items and says where each went. The order
of a loader's globals is an order in which each has one place. -/
open Aeneas Aeneas.Std Result bald_wasm_import_names PartialLoop
namespace WasmPlaces
set_option linter.unusedSimpArgs false

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem cast32 {n : Std.Usize} (h : n.val < 2^32) : (UScalar.cast .U32 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

/-! ## Finding or appending -/

/-- The comparison of keys says whether they are equal. -/
def Exact {K : Type} (e : core.cmp.Eq K) : Prop := ∀ a b, e.partialEqInst.eq a b = ok true ↔ a = b

theorem split_ok {K V : Type} {e : core.cmp.Eq K} (exact_ : Exact e) {k : K} : ∀ {m l : List (K × V)} {found},
    hashbrown_1.map.HashMap.entry.split e k l m = ok found →
      (∀ x, found = some x → x.1 ++ x.2.1 :: x.2.2 = l ++ m ∧ x.2.1.1 = k) ∧ (found = none → k ∉ m.map Prod.fst) := by
  intro m
  induction m with
  | nil =>
    intro l found h
    have := (by simpa [hashbrown_1.map.HashMap.entry.split] using h : none = found)
    subst this
    exact ⟨nofun, fun _ => by simp⟩
  | cons x rest ih =>
    intro l found h
    unfold hashbrown_1.map.HashMap.entry.split at h
    obtain ⟨same, one, h⟩ := bound h
    cases same with
    | true =>
      have := (by simpa using h : some (l, x, rest) = found)
      subst this
      exact ⟨fun y e => by cases e; exact ⟨rfl, ((exact_ _ _).mp one).symm⟩, nofun⟩
    | false =>
      obtain ⟨a, b⟩ := ih (by simpa using h)
      refine ⟨fun y e => by simpa using a y e, fun e => ?_⟩
      have ne : k ≠ x.1 := fun e => by
        have := ok_inj (one.symm.trans ((exact_ _ _).mpr e))
        cases this
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨ne, b e⟩

/-- `ids` has the place of each key, once. `is` says which items a key stands for. -/
structure Interned {K T : Type} (is : K → T → Prop) (ids : List (K × Std.U32)) (items : List T) : Prop where
  once : (ids.map Prod.fst).Nodup
  there : ∀ k i, (k, i) ∈ ids → ∃ x, items[i.val]? = some x ∧ is k x

/-- **One number for each key**, which is the place of its item. No other item moves. -/
theorem intern_ok {K T F : Type} {e : core.cmp.Eq K} (exact_ : Exact e) (hash : core.hash.Hash K) (inst : core.ops.function.FnOnce F Unit T)
    {is : K → T → Prop} {ids : List (K × Std.U32)} {items : alloc.vec.Vec T} (h : Interned is ids items.val) (key : K) (item : F)
    (makes : ∀ x, inst.call_once item () = ok x → is key x) (room : items.val.length < 2^32) :
    Gives (numbers.intern e hash inst ids items key item) fun r => Interned is r.2.1 r.2.2.val ∧ (key, r.1) ∈ (r.2.1 : List (K × Std.U32)) ∧
      (∃ new, r.2.2.val = items.val ++ new) ∧ ∀ p ∈ ids, p ∈ (r.2.1 : List (K × Std.U32)) := by
  unfold numbers.intern
  refine Gives.step fun ⟨en, back⟩ entry => ?_
  unfold hashbrown_1.map.HashMap.entry at entry
  obtain ⟨found, look, entry⟩ := bound entry
  obtain ⟨hit, miss⟩ := split_ok exact_ look
  cases found with
  | some x =>
    obtain ⟨l, x, r⟩ := x
    have entry := (by simpa using entry : _ = en ∧ _ = back)
    obtain ⟨rfl, rfl⟩ := entry
    obtain ⟨whole, is_⟩ := hit _ rfl
    simp only [List.nil_append] at whole
    simp only at is_
    refine Gives.step fun id got_ => Gives.ret ?_
    have got_ : x.2 = id := ok_inj got_
    subst got_
    simp only [hashbrown_1.map.HashMap.entry.back, whole]
    exact ⟨h, by rw [← whole, ← is_]; simp, ⟨[], by simp⟩, fun _ hp => hp⟩
  | none =>
    have entry := (by simpa using entry : _ = en ∧ _ = back)
    obtain ⟨rfl, rfl⟩ := entry
    have fresh := miss rfl
    refine Gives.step fun id c => Gives.step fun t made => Gives.step fun items1 push => Gives.step fun ⟨i1, insert⟩ put => Gives.ret ?_
    have len : (alloc.vec.Vec.len items).val = items.val.length := by simp
    have c : id.val = items.val.length := by rw [← ok_inj c, cast32 (by rw [len]; exact room), len]
    have push := pushed _ push
    have put := (by simpa [hashbrown_1.map.VacantEntry.insert] using put : id = i1 ∧ _ = insert)
    obtain ⟨rfl, rfl⟩ := put
    simp only [hashbrown_1.map.HashMap.entry.back]
    refine ⟨⟨by simp only [List.map_cons, List.nodup_cons]; exact ⟨fresh, h.once⟩, ?_⟩, by simp, ⟨[t], push⟩, fun p hp => List.mem_cons_of_mem _ hp⟩
    intro k i mem
    rw [push]
    rcases List.mem_cons.mp mem with e | mem
    · cases e
      exact ⟨t, by rw [c]; simp, makes t made⟩
    · obtain ⟨x, a, b⟩ := h.there k i mem
      exact ⟨x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a, b⟩

/-- So keys with one number are for one item, and a key has one number. -/
theorem Interned.one {K T : Type} {is : K → T → Prop} {ids : List (K × Std.U32)} {items : List T} (h : Interned is ids items) {k : K} {i j : Std.U32}
    (hi : (k, i) ∈ ids) (hj : (k, j) ∈ ids) : i = j := by
  have := List.inj_on_of_nodup_map h.once hi hj rfl
  exact congrArg Prod.snd this

/-! ## Moving -/

def nums (v : List Std.U32) : List Nat := v.map (·.val)

/-- The next place and element, if there is one. -/
theorem enum_next {T : Type} {e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) e) fun r =>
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

theorem deref {α : Type} (v : alloc.vec.Vec α) : (v.deref : Slice α).val = v.val := by simp [alloc.vec.Vec.deref]

theorem places_ok (n : Nat) (order : Slice Std.U32) (once : (nums order.val).Nodup) (small : order.val.length < 2^32) (places : alloc.vec.Vec Std.U32)
    (size : places.val.length = n) :
    Gives (numbers.arrange_loop0 ⟨⟨order, 0⟩, 0#usize⟩ places) fun r => r.val.length = n ∧
      ∀ new old : Nat, (nums order.val)[new]? = some old → ∃ x : Std.U32, r.val[old]? = some x ∧ x.val = new := by
  unfold numbers.arrange_loop0
  refine Gives.loops (inv := fun x => x.1.iter.slice = order ∧ x.1.count.val = x.1.iter.i ∧ x.2.val.length = n ∧
    ∀ new old : Nat, new < x.1.iter.i → (nums order.val)[new]? = some old → ∃ y : Std.U32, x.2.val[old]? = some y ∧ y.val = new) ?_
    ⟨rfl, rfl, size, by simp⟩
  rintro ⟨e, places⟩ ⟨slice, counted, size, done⟩
  simp only at slice counted size done
  unfold numbers.arrange_loop0.body
  refine Gives.step fun ⟨o, e'⟩ next => ?_
  obtain ⟨ends, more⟩ := enum_next _ next
  have whole : (nums order.val).length = order.val.length := by simp [nums]
  cases o with
  | none =>
    have := ends rfl
    rw [slice] at this
    refine Gives.ret ⟨size, fun new old at_ => done new old ?_ at_⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  | some p =>
    obtain ⟨c, old⟩ := p
    obtain ⟨rfl, here, slice', moved, count'⟩ := more _ _ rfl
    rw [slice] at here
    simp only at slice' moved count'
    refine Gives.step fun i c1 => Gives.step fun ⟨y, set⟩ took => Gives.step fun i1 c2 => Gives.ret ?_
    have v1 : i.val = old.val := by rw [← ok_inj c1]; simp
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have v2 : i1.val = e.iter.i := by rw [← ok_inj c2, cast32 (by omega), counted]
    obtain ⟨was, put⟩ := got_mut _ took
    simp only [v1] at was put
    have here' : (nums order.val)[e.iter.i]? = some old.val := by simp [nums, here]
    refine ⟨slice'.trans slice, by rw [count', moved, counted], by rw [put, List.length_set]; exact size, fun new old' small at_ => ?_⟩
    simp only [moved] at small
    rw [put, List.getElem?_set]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
    · have ne : old.val ≠ old' := by
        intro e
        subst e
        obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp at_
        obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp here'
        exact absurd (once.getElem_inj_iff.mp (a.trans b.symm)) (Nat.ne_of_lt l)
      rw [ite_eq_right ne]
      exact done new old' l at_
    · subst l
      have : old' = old.val := Option.some.inj (at_.symm.trans here')
      subst this
      rw [ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.mp was).1]
      exact ⟨i1, rfl, v2⟩

theorem moved_ok {T : Type} (clone : core.clone.Clone T) (same : ∀ x y, clone.clone x = ok y → y = x) (order : Slice Std.U32) (items empty : alloc.vec.Vec T)
    (none_ : empty.val = []) :
    Gives (numbers.arrange_loop1 clone ⟨order, 0⟩ items empty) fun r => r.val.length = order.val.length ∧
      ∀ new old : Nat, (nums order.val)[new]? = some old → ∃ x, r.val[new]? = some x ∧ items.val[old]? = some x := by
  unfold numbers.arrange_loop1
  refine Gives.loops (inv := fun x => x.1.slice = order ∧ x.1.i ≤ order.val.length ∧ x.2.val.length = x.1.i ∧
    ∀ new old : Nat, new < x.1.i → (nums order.val)[new]? = some old → ∃ y, x.2.val[new]? = some y ∧ items.val[old]? = some y) ?_
    ⟨rfl, Nat.zero_le _, by simp [none_], by simp⟩
  rintro ⟨it, out⟩ ⟨slice, le, size, done⟩
  simp only at slice le size done
  unfold numbers.arrange_loop1.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  have whole : (nums order.val).length = order.val.length := by simp [nums]
  cases o with
  | none =>
    have := (ends rfl).1
    rw [slice] at this
    refine Gives.ret ⟨by omega, fun new old at_ => done new old ?_ at_⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  | some old =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    refine Gives.step fun i c1 => Gives.step fun t took => Gives.step fun t1 copied => Gives.step fun out1 push => Gives.ret ?_
    have v1 : i.val = old.val := by rw [← ok_inj c1]; simp
    have took := got _ took
    rw [v1] at took
    have := same _ _ copied
    subst this
    have push := pushed _ push
    refine ⟨slice'.trans slice, by rw [moved]; exact (List.getElem?_eq_some_iff.mp here).1, by rw [push, moved]; simp [size], fun new old' small at_ => ?_⟩
    simp only [moved] at small
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
    · obtain ⟨y, a, b⟩ := done new old' l at_
      exact ⟨y, by rw [push, List.getElem?_append_left (by omega)]; exact a, b⟩
    · subst l
      have : old' = old.val := Option.some.inj (at_.symm.trans (by simp [nums, here]))
      subst this
      exact ⟨t1, by rw [push, ← size]; simp, took⟩

/-- Items moved, and `places` says where to. -/
structure Moved {T : Type} (old new : List T) (places : List Std.U32) : Prop where
  size : new.length = old.length
  each : ∀ (i : Nat) x, old[i]? = some x → ∃ j : Std.U32, places[i]? = some j ∧ new[j.val]? = some x
  apart : ∀ (i j : Nat) (x : Std.U32), places[i]? = some x → places[j]? = some x → i = j

/-- **Each item is at its new place.** -/
theorem arrange_ok {T : Type} (clone : core.clone.Clone T) (same : ∀ x y, clone.clone x = ok y → y = x) (items : alloc.vec.Vec T) (order : Slice Std.U32)
    (all : (nums order.val).Perm (List.range items.val.length)) (small : items.val.length < 2^32) :
    Gives (numbers.arrange clone items order) fun r => Moved items.val r.2.val r.1.val := by
  have size : order.val.length = items.val.length := by simpa [nums] using all.length_eq
  have once : (nums order.val).Nodup := all.nodup_iff.mpr List.nodup_range
  have mem : ∀ i, i < items.val.length → ∃ j, (nums order.val)[j]? = some i := fun i lt =>
    List.mem_iff_getElem?.mp (all.mem_iff.mpr (List.mem_range.mpr lt))
  unfold numbers.arrange
  refine Gives.step fun places zeros => Gives.step fun it iter => Gives.step fun e enum => Gives.step fun places1 put => ?_
  refine Gives.step fun it1 iter1 => Gives.step fun moved move => Gives.ret ?_
  cases ok_inj iter
  cases ok_inj enum
  cases ok_inj iter1
  have zeros : places.val.length = items.val.length := by
    obtain ⟨v, made, eq, _⟩ := Wasm.Cut.returned (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 (alloc.vec.Vec.len items) rfl)
    have := ok_inj (made.symm.trans zeros)
    subst this
    rw [eq]; simp
  obtain ⟨len, puts⟩ := places_ok _ order once (by omega) places zeros _ put
  obtain ⟨len1, moves⟩ := moved_ok clone same order items _ (by simp [alloc.vec.Vec.with_capacity]) _ move
  refine ⟨len1.trans size, fun i x at_ => ?_, fun i j x hi hj => ?_⟩
  · obtain ⟨j, hj⟩ := mem i (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨y, a, b⟩ := puts j i hj
    obtain ⟨z, c, d⟩ := moves j i hj
    refine ⟨y, a, ?_⟩
    rw [b, c, ← d, at_]
  · change places1.val[i]? = some x at hi
    change places1.val[j]? = some x at hj
    obtain ⟨p, hp⟩ := mem i (by have := (List.getElem?_eq_some_iff.mp hi).1; omega)
    obtain ⟨q, hq⟩ := mem j (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)
    obtain ⟨y, a, b⟩ := puts p i hp
    obtain ⟨z, c, d⟩ := puts q j hq
    have e1 : y = x := Option.some.inj (a.symm.trans hi)
    have e2 : z = x := Option.some.inj (c.symm.trans hj)
    have : p = q := by rw [← b, ← d, e1, e2]
    subst this
    exact Option.some.inj (hp.symm.trans hq)

/-! ## The order of a loader's globals -/

/-- `seen` marks what `order` has, and `order` has nothing twice. -/
structure Seen (n : Nat) (order : List Nat) (seen : List Bool) : Prop where
  size : seen.length = n
  once : order.Nodup
  marks : ∀ i : Nat, seen[i]? = some true ↔ i ∈ order

theorem add_ok {n : Nat} {order : alloc.vec.Vec Std.U32} {seen : Slice Bool} (h : Seen n (nums order.val) seen.val) (i : Std.U32) :
    Gives (got_order.add order seen i) fun r => Seen n (nums r.1.val) r.2.val ∧ i.val ∈ nums r.1.val ∧ ∀ j ∈ nums order.val, j ∈ nums r.1.val := by
  unfold got_order.add
  refine Gives.step fun i1 c => Gives.step fun ⟨b, back⟩ took => ?_
  have v : i1.val = i.val := by rw [← ok_inj c]; simp
  obtain ⟨was, put⟩ : seen.val[i.val]? = some b ∧ ∀ y, (back y).val = seen.val.set i.val y := by
    unfold Slice.index_mut_usize at took
    obtain ⟨y, one, took⟩ := bound took
    have took := (by simpa using took : y = b ∧ Slice.set seen i1 = back)
    obtain ⟨rfl, rfl⟩ := took
    unfold Slice.index_usize at one
    split at one
    · simp at one
    next z here =>
      have : z = y := by simpa using one
      subst this
      exact ⟨by rw [← v]; simpa using here, fun y => by rw [← v]; simp⟩
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp was
  have marked : ∀ j : Nat, (seen.val.set i.val true)[j]? = some true ↔ j = i.val ∨ j ∈ nums order.val := by
    intro j
    rw [List.getElem?_set]
    by_cases e : i.val = j
    · subst e; simp [lt]
    · rw [ite_eq_right e, h.marks]; simp [Ne.symm e]
  cases b with
  | true =>
    have mem : i.val ∈ nums order.val := (h.marks _).mp was
    refine Gives.ret ⟨⟨by simp [core.mem.replace, put, h.size], h.once, fun j => ?_⟩, mem, fun j hj => hj⟩
    simp only [core.mem.replace, put, marked]
    exact ⟨fun o => o.elim (fun e => e ▸ mem) id, .inr⟩
  | false =>
    have out : i.val ∉ nums order.val := fun mem => by
      have := was.symm.trans ((h.marks _).mpr mem)
      simp at this
    refine Gives.step fun order1 push => Gives.ret ?_
    have push := pushed _ push
    have list : nums order1.val = nums order.val ++ [i.val] := by simp [nums, push]
    refine ⟨⟨by simp [core.mem.replace, put, h.size], ?_, fun j => ?_⟩, by simp [list], fun j hj => by simp [list, hj]⟩
    · rw [list]
      exact List.nodup_append.mpr ⟨h.once, by simp, fun a ha b hb e => out (by rw [← List.mem_singleton.mp hb, ← e]; exact ha)⟩
    · simp only [core.mem.replace, put, marked, list, List.mem_append, List.mem_singleton]
      exact Or.comm

/-- A borrowed vector, given back as `add` leaves it. -/
theorem lent {v : alloc.vec.Vec Bool} {s : Slice Bool} {back} (h : lift (alloc.vec.Vec.deref_mut v) = ok (s, back)) :
    s.val = v.val ∧ ∀ t : Slice Bool, (back t).val = t.val := by
  have h := (by simpa [lift, alloc.vec.Vec.deref_mut] using h : _ = s ∧ _ = back)
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, fun _ => rfl⟩

/-- **A loader's globals keep one place each** when they move after the others. Without a result, nothing has moved. -/
theorem reorder_ok (imports : alloc.vec.Vec bald_wasm_object.object.Import) (referenced : alloc.vec.Vec Std.U32) (small : imports.val.length < 2^32) :
    Gives (got_order.reorder imports referenced) fun r => (r.1 = none → r.2 = imports) ∧ ∀ places, r.1 = some places → Moved imports.val r.2.val places.val := by
  have len : (alloc.vec.Vec.len imports).val = imports.val.length := by simp
  unfold got_order.reorder
  refine Gives.step fun seen zeros => Gives.step fun it iter => Gives.step fun e enum => Gives.step fun ⟨order1, seen1⟩ first => ?_
  have start : Seen imports.val.length (nums (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len imports)).val) seen.val := by
    obtain ⟨v, made, eq, _⟩ := Wasm.Cut.returned (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len imports) rfl)
    have := ok_inj (made.symm.trans zeros)
    subst this
    refine ⟨by rw [eq]; simp, by simp [nums, alloc.vec.Vec.with_capacity], fun i => ?_⟩
    rw [eq, List.getElem?_replicate]
    simp [nums, alloc.vec.Vec.with_capacity]
  have h1 : Seen imports.val.length (nums order1.val) seen1.val := by
    unfold got_order.reorder_loop0 at first
    refine Gives.loops (inv := fun x => Seen imports.val.length (nums x.2.1.val) x.2.2.val)
      (post := fun r : alloc.vec.Vec Std.U32 × alloc.vec.Vec Bool => Seen imports.val.length (nums r.1.val) r.2.val) ?_ start _ first
    rintro ⟨e, order, seen⟩ h
    unfold got_order.reorder_loop0.body
    refine Gives.step fun ⟨o, e'⟩ next => ?_
    cases o with
    | none => exact Gives.ret h
    | some p =>
      refine Gives.step fun m _ => ?_
      dsimp only
      split
      · refine Gives.step fun ⟨s, back⟩ borrow => Gives.step fun i2 _ => Gives.step fun ⟨order2, s1⟩ added => Gives.ret ?_
        obtain ⟨view, give⟩ := lent borrow
        have := (add_ok (view ▸ h : Seen _ _ s.val) i2 _ added).1
        simpa [give] using this
      · exact Gives.ret h
  refine Gives.step fun ii into => Gives.step fun ⟨order2, seen2⟩ second => ?_
  have h2 : Seen imports.val.length (nums order2.val) seen2.val := by
    unfold got_order.reorder_loop1 at second
    refine Gives.loops (inv := fun x => Seen imports.val.length (nums x.2.1.val) x.2.2.val)
      (post := fun r : alloc.vec.Vec Std.U32 × alloc.vec.Vec Bool => Seen imports.val.length (nums r.1.val) r.2.val) ?_ h1 _ second
    rintro ⟨e, order, seen⟩ h
    unfold got_order.reorder_loop1.body
    refine Gives.step fun ⟨o, e'⟩ next => ?_
    cases o with
    | none => exact Gives.ret h
    | some i =>
      refine Gives.step fun ⟨s, back⟩ borrow => Gives.step fun ⟨order2, s1⟩ added => Gives.ret ?_
      obtain ⟨view, give⟩ := lent borrow
      have := (add_ok (view ▸ h : Seen _ _ s.val) i _ added).1
      simpa [give] using this
  refine Gives.step fun i2 c => Gives.step fun order3 third => ?_
  have c : i2.val = imports.val.length := by rw [← ok_inj c, cast32 (by rw [len]; exact small), len]
  have h3 : (nums order3.val).Perm (List.range imports.val.length) := by
    unfold got_order.reorder_loop2 at third
    refine Gives.loops (inv := fun x => x.1.end = i2 ∧ Seen imports.val.length (nums x.2.1.val) x.2.2.val ∧ ∀ j < x.1.start.val, j < imports.val.length → j ∈ nums x.2.1.val)
      (post := fun r : alloc.vec.Vec Std.U32 => (nums r.val).Perm (List.range imports.val.length)) ?_ ⟨rfl, h2, by simp⟩ _ third
    rintro ⟨r, order, seen⟩ ⟨ends, h, done⟩
    simp only at ends h done
    unfold got_order.reorder_loop2.body
    by_cases more : r.start.val < r.end.val
    · obtain ⟨⟨o, r'⟩, step, rfl, next, last⟩ := Wasm.Cut.returned (core.iter.range.IteratorRange.next_U32_some_spec r more)
      refine Gives.step fun ⟨o1, r1⟩ eq => ?_
      cases ok_inj (step.symm.trans eq)
      refine Gives.step fun ⟨s, back⟩ borrow => Gives.step fun ⟨order2, s1⟩ added => Gives.ret ?_
      obtain ⟨view, give⟩ := lent borrow
      obtain ⟨a, b, keep⟩ := add_ok (view ▸ h : Seen _ _ s.val) r.start _ added
      refine ⟨last.trans ends, by simpa [give] using a, fun j lt small => ?_⟩
      rw [next] at lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | l
      · exact keep j (done j l small)
      · subst l; exact b
    · obtain ⟨⟨o, r'⟩, step, rfl, _⟩ := Wasm.Cut.returned (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
      refine Gives.step fun ⟨o1, r1⟩ eq => ?_
      cases ok_inj (step.symm.trans eq)
      refine Gives.ret ((List.perm_ext_iff_of_nodup h.once List.nodup_range).mpr fun j => ?_)
      rw [List.mem_range]
      constructor
      · intro mem
        have := (List.getElem?_eq_some_iff.mp ((h.marks j).mpr mem)).1
        rwa [h.size] at this
      · intro lt
        exact done j (by rw [ends, c] at more; omega) lt
  refine Gives.step fun it iter => Gives.step fun e enum => Gives.step fun ⟨b, _⟩ alike => ?_
  cases b with
  | true => exact Gives.ret ⟨fun _ => rfl, nofun⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Gives.step fun ⟨places, moved⟩ put => Gives.ret ⟨nofun, fun p e => ?_⟩
    cases e
    refine arrange_ok _ (fun x y copied => ?_) imports _ ?_ small _ put
    · obtain ⟨m, n, t⟩ := x
      simpa [bald_wasm_object.object.Import.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone, lift, eq_comm] using copied
    · rw [deref]; exact h3

#print axioms intern_ok
#print axioms places_ok
#print axioms moved_ok
#print axioms arrange_ok
#print axioms add_ok
#print axioms reorder_ok
end WasmPlaces
