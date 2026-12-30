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
  function0 _ f := ok (.Ok (), f)
  function1 _ _ _ := ok ()
  function2 s := ok (.Borrowed s)
  function3 _ := ok false
  function4 _ := ok false
  function5 _ _ _ _ := ok ()
  function6 x _ := ok (.Ok x)
  function7 _ := ok (.Ok false)
  function8 _ _ _ := ok (.Ok false)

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

def import_ (n : Str) : bald_wasm_object.object.Import := { module := toStr "env", «name» := n, ty := 0#u32 }

/-- It refers to `t` twice, once with a larger minimum, and to `u` and `v`. -/
def user : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with «name» := toStr "t", kind := 5#u8, flags := 16#u32 }, { symbol with «name» := toStr "t", kind := 5#u8, flags := 16#u32, index := 1#u32 },
    { symbol with «name» := toStr "u", kind := 5#u8, flags := 16#u32, index := 2#u32 }, { symbol with «name» := toStr "v", kind := 5#u8, flags := 16#u32, index := 3#u32 }]
  tables := vec [import_ (toStr "t"), import_ (toStr "t"), import_ (toStr "u"), import_ (toStr "v")]
  table_types := vec [table, { table with minimum := 9#u64 }, table, table] }

/-- The number of each symbol, after one import. `u` and `v` are one import, `w` of module `m`. -/
def imported : Option (List (Option Nat)) :=
  let refs : List (Std.Usize × Std.Usize) := [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize)]
  let same := (5#u8, true, toStr "m", some (toStr "w"), (0#usize, 0#usize))
  match (tables.define_imports (.from [user] (by simp; scalar_tac)) (.from [vec [] (by simp)] (by simp; scalar_tac)) (.from refs (by simp [refs]; scalar_tac))
      (some [(toStr "u", same), (toStr "v", same)]) (vec [(import_ (toStr "f"), table)]) []).match with
  | .ok (.Ok (), _, values) => some (refs.map fun r => ((values : List ((Std.Usize × Std.Usize) × Std.U32)).find? (·.1 = r)).map (·.2.val))
  | _ => none

/-- An object that imports the table of functions and has no symbol for it. -/
def old : bald_wasm_object.object.Object := { object with tables := vec [import_ (toStr "__indirect_function_table")] }

/-- Whether the old object may be in the link if the table of functions is table 0 or 1, and if it is left out of the link. -/
def olds : List (Option Bool) :=
  [(0#u32, true), (1#u32, true), (1#u32, false)].map fun (table, live) =>
    match (tables.check_old (.from [object, old] (by simp; scalar_tac)) (.from [true, live] (by simp; scalar_tac)) (some table)).match with
    | .ok (.Ok ()) => some true
    | .ok (.Err _) => some false
    | _ => none

/-- An object that defines a table and refers to the table of functions. -/
def both : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with kind := 5#u8, index := 1#u32 }, { symbol with «name» := toStr "__indirect_function_table", kind := 5#u8, flags := 16#u32 }]
  tables := vec [import_ (toStr "__indirect_function_table")]
  table_types := vec [table, table] }

/-- The numbers of its two symbols and of the table of functions, which the linker makes or imports. -/
def laid : List (Option (List (Option Nat))) :=
  let refs : List (Std.Usize × Std.Usize) := [(0#usize, 0#usize), (0#usize, 1#usize)]
  [false, true].map fun imported =>
    match (tables.Tables.layout (.from [both] (by simp; scalar_tac)) (.from refs (by simp [refs]; scalar_tac)) (.from [vec [] (by simp)] (by simp; scalar_tac)) none
        (some (imported, table)) false).match with
    | .ok (.Ok t) => some ((refs.map fun r => ((t.values : List ((Std.Usize × Std.Usize) × Std.U32)).find? (·.1 = r)).map (·.2.val)) ++ [t.indirect.map (·.val)])
    | _ => none

def WAS2 := laid
def TableFunctionsImported := laid
def TableFunctionsNamed := laid
def TableOldNumber := olds
def TableOldLive := olds
def TableSymbol := imported
def TableSpelling := imported
def TableBase := numbers
def TableKey := numbers

end WasmTableCases
