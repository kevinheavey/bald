import WasmTableCases
import WasmTableLaid

/-! Tables of the objects in `WasmTableCases`, for which all that the theorems about tables assume holds. That the functions return is observed: the
checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_tables
open WasmTableCases (file user both vec import_ table symbol)
open WasmTablePlaces (Ref defines held)
namespace WasmTableExample

def one (o : bald_wasm_object.object.Object (σ := Unit)) : Slice (bald_wasm_object.object.Object (σ := Unit)) := .from [o] (by simp; scalar_tac)
def types : Slice (alloc.vec.Vec Std.U32) := .from [vec [] (by simp)] (by simp; scalar_tac)
def refs : Slice Ref := .from [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize)] (by simp; scalar_tac)

theorem plain {s : bald_wasm_object.object.Symbol} (h : s.flags = symbol.flags) : bald_wasm_object.object.Symbol.undefined s = ok false := by
  have zero : symbol.flags = 0#u32 := rfl
  unfold bald_wasm_object.object.Symbol.undefined
  have none_ : (0#u32 &&& 16#u32 : Std.U32) = 0#u32 := by decide
  rw [h, zero, none_]; simp [lift]

#guard match (tables.define (one file) types refs 3#u32 (vec [table]) []).match with
  | .ok (.Ok _, _) => true
  | _ => false

/-- **The last symbol of `file` has a number that the first one doesn't have,** as they are different tables. -/
theorem defined {r} (run : tables.define (one file) types refs 3#u32 (vec [table]) [] = ok (.Ok (), r)) : ¬ ∃ v, held r.2 (0#usize, 0#usize) = some v ∧ held r.2 (0#usize, 3#usize) = some v := by
  rintro ⟨v, a, b⟩
  obtain ⟨_, _, places, placed⟩ := WasmTablePlaces.define_ok (one file) types refs 3#u32 (vec [table]) [] (by change 3+1+4 < 2^32; decide) _ run rfl
  have := placed.distinct (i := 0) (j := 3) (k := (0#usize, 1#u32)) (l := (0#usize, 2#u32)) (by simp [refs]) (by simp [refs]) rfl rfl
    ⟨file, _, rfl, rfl, rfl, plain rfl, rfl⟩ ⟨file, _, rfl, rfl, rfl, plain rfl, rfl⟩ a b
  exact absurd this (by decide)

#guard match (tables.define_imports (one user) types refs none (vec [(import_ (toStr "f"), table)]) []).match with
  | .ok (.Ok _, _) => true
  | _ => false

/-- **The second and the third import of `user` are different.** -/
theorem imported {r} (run : tables.define_imports (one user) types refs none (vec [(import_ (toStr "f"), table)]) [] = ok (.Ok (), r)) :
    ¬ ∃ x, r.1.val[1]? = some x ∧ r.1.val[2]? = some x := by
  rintro ⟨x, px, qx⟩
  obtain ⟨_, places, symbols, numbered⟩ := WasmTableImports.imports_ok (one user) types refs none (vec [(import_ (toStr "f"), table)]) [] (by change 1+4 < 2^32; decide) _ run rfl
  exact absurd (numbered.shapes (Nat.le_refl 1) (by change 1 ≤ 2; decide) px qx rfl) (by decide)

#guard match (tables.Tables.layout (one both) (.from [(0#usize, 0#usize), (0#usize, 1#usize)] (by simp; scalar_tac)) types none (some (false, table)) false).match with
  | .ok (.Ok _) => true
  | _ => false

/-- **The table of functions has the number after that of the own table,** and the symbol for it has this number. -/
theorem laid {t} (run : tables.Tables.layout (one both) (.from [(0#usize, 0#usize), (0#usize, 1#usize)] (by simp; scalar_tac)) types none (some (false, table)) false = ok (.Ok t)) :
    held t.values (0#usize, 1#usize) = t.indirect ∧ t.indirect.isSome = true ∧ held t.values (0#usize, 0#usize) ≠ t.indirect := by
  have l := WasmTableLaid.layout_ok _ _ _ _ _ _ (by simp) _ run t rfl
  refine ⟨(l.named (0#usize, 1#usize) (by simp) _ ⟨both, rfl, rfl, rfl⟩ rfl).1, l.there, ?_⟩
  obtain ⟨v, is, _, _, other⟩ := l.defined (0#usize, 0#usize) (by simp) (0#usize, 1#u32) ⟨both, _, rfl, rfl, rfl, plain rfl, rfl⟩
  rw [is]; exact other.symm

#print axioms defined
#print axioms imported
#print axioms laid
end WasmTableExample
