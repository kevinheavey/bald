import WasmValues
import PartialLoop

/-! `intern` finds or appends an item. Its number is its place in the list. -/
open Aeneas Aeneas.Std Result bald_wasm_values PartialLoop
namespace WasmIntern
set_option linter.unusedSimpArgs false

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem cast32 {n : Std.Usize} (h : n.val < 2^32) : (UScalar.cast .U32 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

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
      (r.2.2.val = items.val ∨ ∃ x, inst.call_once item () = ok x ∧ r.2.2.val = items.val ++ [x] ∧ r.1.val = items.val.length) ∧ ∀ p ∈ ids, p ∈ (r.2.1 : List (K × Std.U32)) := by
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
    exact ⟨h, by rw [← whole, ← is_]; simp, by simp, fun _ hp => hp⟩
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
    refine ⟨⟨by simp only [List.map_cons, List.nodup_cons]; exact ⟨fresh, h.once⟩, ?_⟩, by simp, .inr ⟨t, made, push, c⟩, fun p hp => List.mem_cons_of_mem _ hp⟩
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

#print axioms intern_ok
end WasmIntern
