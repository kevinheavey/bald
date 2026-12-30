import WasmTableExample

/-! The numbers of tables that objects define, as the claim reads them: by an object and a table of it, counted without imports. -/
open Aeneas Aeneas.Std Result bald_wasm_tables WasmTablePlaces WasmTableImports WasmTableLaid
namespace WasmTableRows
abbrev Row := Nat × Nat

section
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Symbol `r` defines this table. -/
def Own (objects : Objects (σ := σ)) (r : Ref) (row : Row) : Prop :=
  ∃ o s, objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ s.kind = 5#u8 ∧ bald_wasm_object.object.Symbol.undefined s = ok false ∧
    row.1 = r.1.val ∧ s.index.val = o.tables.val.length+row.2

omit [Calls σ] in
theorem Own.defines {objects : Objects (σ := σ)} {r : Ref} {row : Row} (h : Own objects r row) :
    ∃ k, defines objects r k ∧ k.1.val = row.1 ∧ ∃ o, objects.val[row.1]? = some o ∧ k.2.val = o.tables.val.length+row.2 := by
  obtain ⟨o, s, a, b, kind, und, same, index⟩ := h
  exact ⟨(r.1, s.index), ⟨o, s, a, b, kind, und, rfl⟩, same.symm, o, by rw [same]; exact a, index⟩

open Classical in
/-- The number of a table: that of a symbol for it. This is `item .table` of the claim's `Assigned`. -/
noncomputable def number (objects : Objects (σ := σ)) (refs : List Ref) (values : List (Ref × Std.U32)) (row : Row) : Option Nat :=
  if h : ∃ r, r ∈ refs ∧ Own objects r row then (held values h.choose).map (·.val) else none

/-- **Exactly the tables that a symbol of the list defines have a number,** no two have the same, and none that of the table of functions. -/
theorem rows_ok {objects : Objects (σ := σ)} {type_maps : Slice (alloc.vec.Vec Std.U32)} {refs : List Ref} {indirect : Option (Bool × TableType)} {t : tables.Tables}
    (l : Laid objects type_maps refs indirect t) :
    (∀ row, (number objects refs t.values row).isSome = true ↔ ∃ r ∈ refs, Own objects r row) ∧
      (∀ p q n, number objects refs t.values p = some n → number objects refs t.values q = some n → p = q) ∧
      ∀ p v, t.indirect = some v → number objects refs t.values p ≠ some v.val := by
  have one : ∀ {p n}, number objects refs t.values p = some n → ∃ r, r ∈ refs ∧ Own objects r p ∧ ∃ v, held t.values r = some v ∧ v.val = n := by
    intro p n h
    unfold number at h
    split at h
    next is => exact ⟨_, is.choose_spec.1, is.choose_spec.2, Option.map_eq_some_iff.mp h⟩
    · cases h
  refine ⟨fun row => ⟨fun h => ?_, fun h => ?_⟩, fun p q n hp hq => ?_, fun p v there h => ?_⟩
  · obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨r, mem, own, _⟩ := one h
    exact ⟨r, mem, own⟩
  · unfold number
    rw [dite_eq_left h]
    obtain ⟨mem, own⟩ := h.choose_spec
    obtain ⟨k, d, _⟩ := own.defines
    obtain ⟨v, is, _⟩ := l.defined _ mem k d
    rw [is]; rfl
  · obtain ⟨r, mr, op, v, hr, vr⟩ := one hp
    obtain ⟨s, ms, oq, w, hs, vs⟩ := one hq
    obtain ⟨k, dk, k1, o, ho, k2⟩ := op.defines
    obtain ⟨j, dj, j1, o', ho', j2⟩ := oq.defines
    have same : v = w := UScalar.eq_of_val_eq (vr.trans vs.symm)
    have := l.apart r mr s ms k j dk dj (by rw [hr, hs, same])
    subst this
    have first : p.1 = q.1 := k1.symm.trans j1
    rw [← first] at ho'
    cases ho.symm.trans ho'
    exact Prod.ext first (by omega)
  · obtain ⟨r, mr, op, w, hr, vr⟩ := one h
    obtain ⟨k, dk, _⟩ := op.defines
    obtain ⟨w', is, _, _, other⟩ := l.defined r mr k dk
    cases hr.symm.trans is
    exact other (there.trans (congrArg some (UScalar.eq_of_val_eq vr.symm)))

end

#guard match (tables.Tables.layout (WasmTableExample.one WasmTableCases.both) (.from [(0#usize, 0#usize), (0#usize, 1#usize)] (by simp; scalar_tac)) WasmTableExample.types none
    (some (false, WasmTableCases.table)) false).match with
  | .ok (.Ok _) => true
  | _ => false

/-- **The table that `both` defines has a number.** Its first table is an import, so it has number 0 without imports. -/
theorem read {t} (run : tables.Tables.layout (WasmTableExample.one WasmTableCases.both) (.from [(0#usize, 0#usize), (0#usize, 1#usize)] (by simp; scalar_tac)) WasmTableExample.types none
    (some (false, WasmTableCases.table)) false = ok (.Ok t)) : (number (WasmTableExample.one WasmTableCases.both) [(0#usize, 0#usize), (0#usize, 1#usize)] t.values (0, 0)).isSome = true := by
  have l := layout_ok _ _ _ _ _ _ (by simp) _ run t rfl
  rw [Slice.from_val] at l
  exact ((rows_ok l).1 (0, 0)).mpr ⟨(0#usize, 0#usize), by simp, WasmTableCases.both, _, rfl, rfl, rfl, WasmTableExample.plain rfl, rfl, rfl⟩

#print axioms rows_ok
#print axioms read
end WasmTableRows
