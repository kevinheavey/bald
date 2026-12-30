import WasmPatch

/-! One small object that names a variable, a thread-local, two functions and a type, and what the patcher writes for each. -/
open Aeneas Aeneas.Std Result bald_wasm_patch
namespace WasmPatchCases

/-- Nothing that an example reaches uses these types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 _ _ := Unit
  type2 := Unit
  type3 _ _ := Unit
  type4 _ := Unit
  type5 _ _ := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 _ := Unit
  type10 _ := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Unit
  type18 := Unit
  type19 := Unit
  type20 := Unit
  type21 := Unit
  type22 := Unit
  type23 := Unit

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

/-- References lead to themselves, all errors are one value, and only the second symbol is in the output without being used. -/
instance calls : Calls Unit where
  function0 _ f := ok (.Ok (), f)
  function1 _ _ h := ok h
  function2 _ _ h := ok h
  function3 _ _ _ _ h := ok h
  function4 _ _ _ := ok ()
  function5 _ _ _ _ := ok ()
  function6 _ _ := ok (.Ok 77#u64)
  function7 _ _ r := ok r
  function8 _ := ok ()
  function9 := ok ()
  function10 _ _ _ _ := ok ()
  function11 _ _ _ _ := ok (.Err ())
  function12 _ _ _ _ _ b := ok (.Ok (), b)
  function13 _ r := ok (if r.2 = 1#usize then some 3000#u64 else none)
  function14 _ _ := ok none
  function15 _ r _ := ok (if r.2 = 2#usize then some () else none)
  function16 _ _ _ := ok (some 50#u64)

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def options : bald_wasm_options.Options := by any
def object : bald_wasm_object.object.Object := by any
def symbol : bald_wasm_object.object.Symbol := by any
def chunk : bald_wasm_object.object.Chunk := by any
def places : bald_wasm_compress.compress.locations.Locations := .Simple (by any)
def patcher : Patcher := by any

abbrev Row := bald_wasm_object.object.Reloc

/-- A missing weak function, a variable, a function, a thread-local and two more functions. -/
def symbols := vec [
  { symbol with kind := 0#u8, flags := 17#u32 }, { symbol with kind := 1#u8, index := 0#u32 }, { symbol with kind := 0#u8 },
  { symbol with kind := 1#u8, index := 1#u32, flags := 256#u32 }, { symbol with kind := 0#u8 }, { symbol with kind := 0#u8 }]

def body : List Row := [⟨0#u8, 1#usize, 2#u32, 0#i64⟩, ⟨21#u8, 7#usize, 3#u32, 2#i64⟩, ⟨6#u8, 13#usize, 0#u32, 0#i64⟩,
  ⟨12#u8, 19#usize, 2#u32, 0#i64⟩, ⟨1#u8, 25#usize, 0#u32, 0#i64⟩]
def segment : List Row := [⟨5#u8, 0#usize, 1#u32, (-8)#i64⟩, ⟨2#u8, 4#usize, 2#u32, 0#i64⟩, ⟨23#u8, 8#usize, 1#u32, 0#i64⟩]

def file : bald_wasm_object.object.Object := { object with
  symbols
  relocations := .Wide (vec (body ++ segment) (by simp [body, segment]; scalar_tac))
  code := vec [{ chunk with bytes := slice (.replicate 31 1#u8) (by simp; scalar_tac), relocs := ⟨0#usize, 5#usize⟩ }]
  data := vec [{ chunk with bytes := slice (.replicate 13 7#u8) (by simp; scalar_tac), relocs := ⟨5#usize, 8#usize⟩ }, { chunk with tls := true }] }

def row {α : Type} (l : List α) (n : Std.Usize) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : bald_ragged_table.RaggedTable α :=
  ⟨slice [0#usize, n], vec l h⟩

/-- A program with its variables from address 1024 on, one table entry before them, and thread-locals at 1040. Function 7 is a stub.
The last function is imported. -/
def link : Patcher := { patcher with
  opts := { options with module := { options.module with table_base := 1#u64 } }
  inputs := ⟨vec [file], slice [vec [9#u32]], vec [true]⟩
  values := ⟨row [core.num.U64.MAX, 1028#u64, 3#u64, 1044#u64, 7#u64, 4#u64] 6#usize, none⟩
  table_ids := .Sparse [(3#u64, 5#u64), (4#u64, 6#u64)]
  got := ⟨[((0#usize, 1#usize), 2#u32)], true⟩
  dynamic_got := ⟨[((0#usize, 5#usize), 1#u32)], true⟩
  call_imports := [((0#usize, 5#usize), 0#u32)]
  signature_stub_ids := [7#u64]
  address_limit := 4294967295#u64
  tls_base := 1040#u64
  data_addrs := row [some 1024#u64, some 1040#u64] 2#usize
  resolution_cache := .Narrow (row (.replicate 6 core.num.U64.MAX) 6#usize (by simp; scalar_tac)) }

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

/-- What the patcher writes for one relocation in a body, `some none` if it refuses it. -/
def value (kind : Std.U8) (symbol : Std.U32) (addend : Std.I64) : Option (Option Nat) :=
  (get (Patcher.value link 0#usize ⟨kind, 0#usize, symbol, addend⟩ none)).map fun
    | .Ok v => some v.val
    | .Err _ => none

def filled (relocs : core.ops.range.Range Std.Usize) : Option (Option (List Nat)) :=
  let bytes := slice (.replicate 31 1#u8) (by simp; scalar_tac)
  (get (PatchSource.in_place ⟨link, 0#usize, { chunk with bytes, relocs }⟩ places bytes)).map fun
    | (.Ok _, b) => some (b.val.map (·.val))
    | (.Err _, _) => none

def PatchBase := value 21#u8 3#u32 2#i64
def PatchStub := value 1#u8 4#u32 0#i64
def PatchCall := value 26#u8 5#u32 0#i64
def PatchGlobal := value 13#u8 1#u32 0#i64
def PatchImport := value 1#u8 5#u32 0#i64
def PatchStore := filled ⟨0#usize, 5#usize⟩
/-- The body refers to a variable relative to its own place, which only data can. -/
def PatchBody := filled ⟨7#usize, 8#usize⟩
def PatchData : Option (Option (List Nat)) :=
  (get (Patcher.patch_data link 0#usize 0#usize places ⟨.new _⟩)).map fun
    | (.Ok b, _) => some (b.val.map (·.val))
    | (.Err _, _) => none

/-- What a mention of a symbol becomes in a list of functions with an attribute, if no code or data uses the first two. -/
def mention (kind : Std.U8) (symbol : Std.U32) (addend : Std.I64) : Option Nat :=
  let values := ⟨row [core.num.U64.MAX, core.num.U64.MAX, 3#u64, 1044#u64, 7#u64, 4#u64] 6#usize, none⟩
  (get (Patcher.mention { link with tls_debug := true, values } 0#usize ⟨kind, 0#usize, symbol, addend⟩ .MinusOne places)).bind fun
    | .Ok v => some v.val
    | .Err _ => none

/-- A function that is gone, one that traps, one without a table entry, and the place of one. -/
def PatchMention := [mention 2#u8 0#u32 0#i64, mention 2#u8 4#u32 0#i64, mention 2#u8 3#u32 0#i64, mention 8#u8 2#u32 0#i64]
def PatchBlock := mention 5#u8 3#u32 2#i64
/-- A variable that only this mentions. -/
def PatchEmitted := mention 5#u8 1#u32 1#i64
def PatchGone := (get (tombstone (toStr "llvm.func_attr.x"))).map (· matches .MinusOne)

/-- What an address counts from: 0 for none, 1 for a base and 2 for a loader's global. Then the global, and the offset. -/
def parts : bald_wasm_shared.shared.Address → List Nat
  | .Absolute n => [0, 0, n.val]
  | .BasePlus g n => [1, g.val, n.val]
  | .GotPlus g n => [2, g.val, n.val]

/-- The same program as a movable module. Its data is where global 8 says, and its functions where global 9 does. -/
def movable : Patcher := { link with
  opts := { link.opts with module := { link.opts.module with kind := .Shared }, threading := .SharedMemory }
  inputs := ⟨vec [{ file with data := vec [{ chunk with relocs := ⟨5#usize, 7#usize⟩ }, { chunk with relocs := ⟨5#usize, 6#usize⟩, tls := true }] }],
    slice [vec [9#u32]], vec [true]⟩ }
/-- There, an offset from the base of memory to the variable, and to a symbol with a fixed address instead of it. -/
def offset (flags : Std.U32) : Option (Option Nat) :=
  let symbols := vec [symbol, { symbol with kind := 1#u8, index := 0#u32, flags }]
  (get (Patcher.value { movable with inputs := ⟨vec [{ file with symbols }], slice [vec [9#u32]], vec [true]⟩ } 0#usize ⟨11#u8, 0#usize, 1#u32, 0#i64⟩ none)).map fun
    | .Ok v => some v.val
    | .Err _ => none
def PatchFixed := (offset 0#u32, offset 512#u32)
def bases : stores.Bases := ⟨8#u32, 9#u32, 3#usize, false⟩

def target (symbol : Std.Usize) : Option (List Nat) :=
  (get (stores.Patcher.target_address movable bases (0#usize, symbol) 1#i64)).bind fun | .Ok a => some (parts a) | .Err _ => none

def stored (own : Bool) : Option (List (Nat × List Nat)) :=
  (get (stores.Patcher.stores movable bases (slice [(0#usize, 0#usize), (0#usize, 1#usize)]) own)).bind fun
    | .Ok l => some (l.val.map fun x => (x.1.val, parts x.2))
    | .Err _ => none

def StoreMissing := target 0#usize
def StoreMoves := target 1#usize
def StoreEntry := target 2#usize
def StoreGiven := target 5#usize
def StorePlace := stored false
def StoreBlock := stored true

/-- It has a global for the address of each symbol but the last, which a loader supplies. -/
def owning : Patcher := { movable with
  got := ⟨[((0#usize, 0#usize), 6#u32), ((0#usize, 1#usize), 2#u32), ((0#usize, 2#usize), 3#u32), ((0#usize, 3#usize), 4#u32), ((0#usize, 4#usize), 7#u32),
    ((0#usize, 5#usize), 1#u32)], true⟩ }

def GlobalLate : Option (List (Nat × List Nat)) :=
  (get (addresses.Patcher.global_addresses owning bases (.new _))).bind fun
    | (.Ok _, l) => some (l.val.map fun x => (x.1.val, parts x.2))
    | (.Err _, _) => none
def GlobalTarget := GlobalLate
def GlobalOuter := GlobalLate

def placed (p : Patcher) : Option (List (Nat × Nat)) :=
  (get (addresses.Patcher.thread_addresses p)).map (·.val.map fun x => (x.1.val, x.2.val))
def GlobalPlace := placed owning
/-- Here the thread-local is missing. -/
def GlobalMissing :=
  let symbols := vec [symbol, symbol, symbol, { symbol with kind := 1#u8, flags := 272#u32 }, symbol, symbol]
  placed { owning with inputs := ⟨vec [{ file with symbols }], slice [vec [9#u32]], vec [true]⟩ }

end WasmPatchCases
