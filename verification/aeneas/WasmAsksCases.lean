import WasmAsks

/-! What the checks of addresses find in a small object with one function and one data segment. -/
open Aeneas Aeneas.Std Result bald_wasm_asks
namespace WasmAsksCases

/-- Nothing that an example reaches uses these types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

instance calls : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ _ _ h := ok h

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def object : bald_wasm_object.object.Object := by any
def chunk : bald_wasm_object.object.Chunk := by any

/-- A type and the symbol that it names. -/
def row (kind : Std.U8) (index : Std.U32) : bald_wasm_object.object.Reloc := ⟨kind, 0#usize, index, 0#i64⟩

/-- An object whose code has the first `n` of these relocations, and its data the others. -/
def file (rows : alloc.vec.Vec bald_wasm_object.object.Reloc) : Slice bald_wasm_object.object.Object :=
  slice [{ object with relocations := .Wide rows }]
def chunks (n all : Std.Usize) : Slice (Std.Usize × bald_wasm_object.object.Chunk) :=
  slice [(0#usize, { chunk with relocs := ⟨0#usize, n⟩ }), (0#usize, { chunk with relocs := ⟨n, all⟩ })]

/-- Symbols from the second on are imported. -/
def imported : core.ops.function.Fn Unit (Std.Usize × Std.Usize) Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ r => ok (decide (1 ≤ r.2.val)) }, call_mut := fun _ r => ok (decide (1 ≤ r.2.val), ()) }
  call := fun _ r => ok (decide (1 ≤ r.2.val))

def same : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Std.Usize × Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ r => ok r }, call_mut := fun _ r => ok (r, ()) }
  call := fun _ r => ok r

/-- The first symbol is in the module, the second once for each thread, and the loader has the rest. -/
def place (r : Std.Usize × Std.Usize) : Reach :=
  if r.2.val = 0 then .Here else if r.2.val = 1 then .PerThread else .Preempted
def reaches : core.ops.function.Fn Unit (Std.Usize × Std.Usize) Reach where
  FnMutInst := { FnOnceInst := { call_once := fun _ r => ok (place r) }, call_mut := fun _ r => ok (place r, ()) }
  call := fun _ r => ok (place r)

def asks := vec [row 18#u8 0#u32, row 6#u8 1#u32, row 4#u8 1#u32, row 24#u8 1#u32, row 12#u8 0#u32, row 5#u8 1#u32]
def refused (pic : Bool) : Option (List (Nat × Nat)) :=
  match (unknown_addresses imported (file asks) (chunks 3#usize 6#usize) pic ()).match with
  | .ok v => some (v.val.map fun r => (r.kind.val, r.symbol.val))
  | _ => none

/-- In PIC output, and in other output. -/
def ReachKind := (refused true, refused false)
def ReachTable := (refused true, refused false)

def words (rows : alloc.vec.Vec bald_wasm_object.object.Reloc) (n : Std.Usize) : Option Bool :=
  match (words_in_code (file rows) (chunks n n)).match with | .ok b => some b | _ => none
def ReachWord := (words (vec [row 4#u8 0#u32, row 19#u8 0#u32]) 2#usize, words (vec [row 4#u8 0#u32]) 1#usize)

def loaded (rows : alloc.vec.Vec bald_wasm_object.object.Reloc) (n : Std.Usize) : Option (Option (List Nat)) :=
  match (from_loader same reaches (file rows) (chunks 1#usize n) () ()).match with
  | .ok (.Ok v) => some (some (v.val.map fun r => r.2.val))
  | .ok (.Err _) => some none
  | _ => none

/-- Each symbol from the loader once, and then a pointer that can't reach a thread-local. -/
def found := (loaded (vec [row 13#u8 3#u32, row 5#u8 2#u32, row 23#u8 0#u32, row 2#u8 3#u32, row 7#u8 1#u32]) 5#usize,
  loaded (vec [row 5#u8 2#u32, row 27#u8 1#u32]) 2#usize)
def ReachRelative := found
def ReachGlobal := found

end WasmAsksCases
