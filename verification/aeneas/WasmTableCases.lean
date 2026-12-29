import WasmTables

/-! An object that defines two tables, one of them under two names, and imports one. -/
open Aeneas Aeneas.Std Result bald_wasm_tables
namespace WasmTableCases

/-- Nothing that the example reaches uses these types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 _ _ _ := Unit
  type6 := Unit

instance calls : Calls Unit where
  function0 := ok (toStr "__indirect_function_table")
  function1 t := ok t
  function2 x _ := ok (.Ok x)

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩

def symbol : bald_wasm_object.object.Symbol := by any
def object : bald_wasm_object.object.Object := by any
def table : bald_wasm_types.table_type.TableType := by any

def file : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with kind := 5#u8, index := 1#u32 }, { symbol with kind := 5#u8, index := 1#u32 },
    { symbol with kind := 5#u8, flags := 16#u32 }, { symbol with kind := 5#u8, index := 2#u32 }]
  table_types := vec [table, table, table] }

/-- The number of each symbol, after three imports and one table of the linker's own. -/
def numbers : Option (List (Option Nat)) :=
  let refs : List (Std.Usize × Std.Usize) := [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize)]
  match (tables.define (.from [file] (by simp; scalar_tac)) (.from [vec [] (by simp)] (by simp; scalar_tac)) (.from refs (by simp [refs]; scalar_tac)) 3#u32 (vec [table]) []).match with
  | .ok (.Ok (), _, values) => some (refs.map fun r => ((values : List ((Std.Usize × Std.Usize) × Std.U32)).find? (·.1 = r)).map (·.2.val))
  | _ => none

def TableBase := numbers
def TableKey := numbers

end WasmTableCases
