import WasmPlaceAll
import WasmNumbers

/-! From what `segments_ok` says of Bald's lists and tables to the facts about segments that stage `Numbers` asks for (`Given`). -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout
namespace WasmPlace

/-- A segment, by the numbers of its object and of itself. -/
def rowOf (k : Key) : Nat × Nat := (k.1.val, k.2.val)

theorem rowOf_inj {k q : Key} (h : rowOf k = rowOf q) : k = q := by
  injection h with a b
  exact Prod.ext (UScalar.eq_of_val_eq a) (UScalar.eq_of_val_eq b)

variable {K L : Type}

def Owner.map (f : K → L) : Owner K → Owner L
  | .own k => .own (f k)
  | .pool j => .pool j

/-- Placement doesn't depend on how segments are named. -/
theorem Placing.map (f : K → L) {r : Rules K} {q : Rules L} (align : ∀ k, q.align (f k) = r.align k) (size : ∀ k, q.size (f k) = r.size k)
    (pool : ∀ k, q.pool? (f k) = r.pool? k) (length : q.length = r.length) {n e : Nat} {base base' ks xs rows} (h : Placing r n base ks xs e base' rows) :
    Placing q n base (ks.map f) xs e base' (rows.map fun x => (x.1.map f, x.2)) := by
  induction h with
  | nil => exact .nil
  | gap le _ ih => exact .gap le ih
  | @own _ _ k _ _ _ _ _ _ no least _ ih =>
    have := Placing.own (r := q) (k := f k) (by rw [pool]; exact no) (by rw [align]; exact least) (by rw [size]; exact ih)
    simpa [Owner.map, size] using this
  | @first _ _ k j _ _ _ _ _ _ yes fresh _ ih =>
    have := Placing.first (r := q) (k := f k) (by rw [pool]; exact yes) fresh (by rw [length]; exact ih)
    simpa [Owner.map, length] using this
  | @again _ _ k _ _ _ _ _ _ _ _ yes there _ ih => exact .again (k := f k) (by rw [pool]; exact yes) there ih

open Classical in
/-- Rules about Bald's keys, as rules about rows. Other rows have no meaning. -/
noncomputable def Rules.rows (r : Rules Key) : Rules (Nat × Nat) :=
  let at_ {α : Type} (f : Key → α) (other : α) (x : Nat × Nat) : α := if h : ∃ k, rowOf k = x then f h.choose else other
  { align := at_ r.align 0, size := at_ r.size 0, pool? := at_ r.pool? none, length := r.length }

theorem rows_at {α : Type} (f : Key → α) (other : α) (k : Key) (dec : Decidable (∃ q, rowOf q = rowOf k)) :
    (if h : ∃ q, rowOf q = rowOf k then f h.choose else other) = f k := by
  have h : ∃ q, rowOf q = rowOf k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  exact congrArg f (rowOf_inj h.choose_spec)

theorem Rules.rows_align (r : Rules Key) (k : Key) : r.rows.align (rowOf k) = r.align k := rows_at r.align 0 k _
theorem Rules.rows_size (r : Rules Key) (k : Key) : r.rows.size (rowOf k) = r.size k := rows_at r.size 0 k _
theorem Rules.rows_pool (r : Rules Key) (k : Key) : r.rows.pool? (rowOf k) = r.pool? k := rows_at r.pool? none k _

/-- The address that Bald's table has for a segment. -/
def address (t : Table) (r : Nat × Nat) : Option Nat := (((t[r.1]?).bind (·[r.2]?)).join).map (·.val)

/-- What the table has comes from the list. -/
theorem Puts.back {t ks xs t'} (h : Puts t ks xs t') (once : ks.Nodup) (empty : ∀ k a, look t k ≠ some (some a)) {k : Key} {x : Std.U64}
    (at_ : look t' k = some (some x)) : ∃ i : Nat, ks[i]? = some k ∧ xs[i]? = some x.val := by
  by_cases mem : k ∈ ks
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    have same : ks.length = xs.length := by
      clear once empty at_ mem hi
      induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have hx : xs[i]? = some (xs[i]'(same ▸ lt)) := List.getElem?_eq_getElem _
    obtain ⟨y, there, is_⟩ := h.holds once hi hx
    rw [at_] at there
    cases there
    exact ⟨i, hi, by rw [hx, is_]⟩
  · rw [h.other mem] at at_
    exact absurd at_ (empty k x)

/-- **Segments have the addresses that placement gives them.** `ks` is the list of live segments. This is `placing`, `once` and `data` of `Given`. -/
theorem segments_given {r : Rules Key} {n e : Nat} {ks : List Key} {xs base rows t0 t} (placed : Placing r n (fun _ => none) ks xs e base rows) (puts : Puts t0 ks xs t)
    (empty : ∀ k a, look t0 k ≠ some (some a)) (once : ks.Nodup) (inside : ∀ o i a, (t[o]?).bind (·[i]?) = some (some a) → o ≤ Std.Usize.max ∧ i ≤ Std.Usize.max) :
    Placing r.rows n (fun _ => none) (ks.map rowOf) xs e base (rows.map fun x => (x.1.map rowOf, x.2)) ∧ (ks.map rowOf).Nodup ∧
      ∀ q a, address t q = some a → ∃ i : Nat, (ks.map rowOf)[i]? = some q ∧ xs[i]? = some a := by
  refine ⟨placed.map rowOf r.rows_align r.rows_size r.rows_pool rfl, ?_, ?_⟩
  · rw [List.nodup_map_iff fun _ _ => rowOf_inj]; exact once
  · rintro ⟨o, i⟩ a h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    have hx := Option.join_eq_some_iff.mp hx
    obtain ⟨lo, li⟩ := inside o i x hx
    let k : Key := (UScalar.ofNatCore (ty := .Usize) o (by scalar_tac), UScalar.ofNatCore (ty := .Usize) i (by scalar_tac))
    obtain ⟨j, hj, hv⟩ := puts.back once empty (k := k) (x := x) hx
    exact ⟨j, by rw [List.getElem?_map, hj]; rfl, hv⟩

/-- **Exactly the segments of the list have an address.** This is `data` of `Assigned.Covers`, if the list has what the walk marked. -/
theorem segments_marked {ks : List Key} {xs t0 t} (puts : Puts t0 ks xs t) (empty : ∀ k a, look t0 k ≠ some (some a)) (once : ks.Nodup)
    (inside : ∀ o i a, (t[o]?).bind (·[i]?) = some (some a) → o ≤ Std.Usize.max ∧ i ≤ Std.Usize.max) (q : Nat × Nat) :
    (address t q).isSome = true ↔ q ∈ ks.map rowOf := by
  constructor
  · intro h
    obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp h
    have hx := Option.join_eq_some_iff.mp hx
    obtain ⟨lo, li⟩ := inside q.1 q.2 x hx
    let k : Key := (UScalar.ofNatCore (ty := .Usize) q.1 (by scalar_tac), UScalar.ofNatCore (ty := .Usize) q.2 (by scalar_tac))
    obtain ⟨j, hj, _⟩ := puts.back once empty (k := k) (x := x) hx
    exact List.mem_map.mpr ⟨k, List.mem_of_getElem? hj, rfl⟩
  · intro h
    obtain ⟨k, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    have same : ks.length = xs.length := by
      clear once empty h mem hi inside
      induction puts with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨x, there, _⟩ := puts.holds once hi (List.getElem?_eq_getElem (same ▸ lt))
    have there : (t[k.1.val]?).bind (·[k.2.val]?) = some (some x) := there
    simp [address, rowOf, there]

#print axioms segments_marked
#print axioms segments_given
end WasmPlace
