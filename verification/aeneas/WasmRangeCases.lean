import WasmMemoryValues

/-! One observation for each way in which the range of a section could be wrong, and the numbers of four symbols of one object. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_values
namespace WasmRangeCases

def items (T : Type) : core.iter.traits.iterator.Iterator (List T) T := { next := fun rest => ok (rest.head?, rest.tail) }

abbrev Key := Std.Usize × Std.Usize

/-- A segment's range is in its key. -/
def spans : core.ops.function.Fn Unit Key (Std.U64 × Std.U64) := by
  refine { FnMutInst := { FnOnceInst := { call_once := fun _ k => ok (UScalar.cast .U64 k.1, UScalar.cast .U64 k.2) }, call_mut := fun _ k => ok ((UScalar.cast .U64 k.1, UScalar.cast .U64 k.2), ()) }, call := fun _ k => ok (UScalar.cast .U64 k.1, UScalar.cast .U64 k.2) }

/-- The range of section `a`, which has two segments and a thread-local. -/
def range : Option (Option (Nat × Nat)) :=
  match (range.ranges (items Str) (items (Str × Bool × Key)) spans [toStr "a", toStr ""]
      [(toStr "a", false, 8#usize, 12#usize), (toStr "b", false, 12#usize, 16#usize), (toStr "a", false, 16#usize, 20#usize), (toStr "a", true, 24#usize, 28#usize)] ()).match with
  | .ok found => ((found : List (Str × Option (Std.U64 × Std.U64))).lookup (toStr "a")).map fun r => r.map fun r => (r.1.val, r.2.val)
  | _ => none

def RangeAround := range
def RangeSection := range
def RangeBound : Option Nat := match (range.bound (some (3#u64, 5#u64)) true 0#u64).match with
  | .ok n => some n.val
  | _ => none

/-- Nothing that the example reaches uses these types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit

/-- A merged string is at 77. -/
instance calls : Calls Unit where
  function0 _ := ok false
  function1 _ := ok false
  function2 _ _ _ := ok (some 77#u64)

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩

def symbol : bald_wasm_object.object.Symbol := by any
def object : bald_wasm_object.object.Object := by any
def import_ : bald_wasm_object.object.Import := by any

/-- It imports a function and two globals. Its symbols are function 1, data 3 bytes into two segments, of which the second has merged strings, and global 2. -/
def file : bald_wasm_object.object.Object := { object with
  imports := vec [import_]
  globals := vec [import_, import_]
  data_strings := vec [false, true]
  symbols := vec [{ symbol with index := 1#u32 }, { symbol with kind := 1#u8, offset := 3#u64 }, { symbol with kind := 1#u8, index := 1#u32, offset := 3#u64 },
    { symbol with kind := 2#u8, index := 2#u32 }] }

def objects : Slice (bald_wasm_object.object.Object (σ := Unit)) := .from [file] (by simp; scalar_tac)

/-- The numbers of the first three symbols. The function has number 9, and the segments are at 40 and 50. -/
def defines : List (Option (Option Nat)) :=
  [0#usize, 1#usize, 2#usize].map fun i =>
    match (do defined file (← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Symbol) file.symbols i) 0#usize [[some 9#u32, some 10#u32]] [[some 40#u64, some 50#u64]] ()).match with
    | .ok (.Ok v) => some (v.map (·.val))
    | _ => none

/-- The number of the global, which is 6, in a table for four symbols. -/
def items_ : Option (Option Nat) :=
  let empty := core.num.U64.MAX
  match (number_items objects (.from [(0#usize, 0#usize), (0#usize, 3#usize)] (by simp; scalar_tac)) 2#u8 ⟨[[some 6#u32, some 7#u32, some 8#u32]]⟩
      ⟨[[empty, empty, empty, empty]], none⟩).match with
  | .ok v => some ((((v.entries : List (List Std.U64))[0]?).bind (·[3]?)).map (·.val))
  | _ => none

/-- Symbol 0 gets 5 from the caller, and symbol 3 nothing. -/
def told : core.ops.function.Fn Unit ((Std.Usize × Std.Usize) × bald_wasm_object.object.Symbol) (Option (Option Std.U64)) :=
  let say (x : (Std.Usize × Std.Usize) × bald_wasm_object.object.Symbol) : Result (Option (Option Std.U64)) := ok (if x.1.2 = 0#usize then some (some 5#u64) else if x.1.2 = 3#usize then some none else none)
  { FnMutInst := { FnOnceInst := { call_once := fun _ r => say r }, call_mut := fun _ r => do let x ← say r; ok (x, ()) }, call := fun _ r => say r }

/-- What the four symbols have in the end. The last one had 8 before. -/
def stored : Option (List Nat) :=
  let empty := core.num.U64.MAX
  match (number_symbols told objects (.from [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize)] (by simp; scalar_tac))
      [[some 9#u32, some 10#u32]] [[some 40#u64, some 50#u64]] () () ⟨[[empty, empty, empty, 8#u64]], none⟩).match with
  | .ok (.Ok (), v) => ((v.entries : List (List Std.U64))[0]?).map (·.map (·.val))
  | _ => none

def SymbolStored := stored
def SymbolFunction := defines
def SymbolOffset := defines
def SymbolImports := items_

end WasmRangeCases
