import WasmResolution

/-! Two definitions of one name, in files of their own, on which each fault shows. -/
open Aeneas Aeneas.Std Result bald_wasm_resolution
namespace WasmWinnerCases

instance : Foreign Unit := ⟨fun _ => Unit,Unit,Unit,Unit,Unit,fun _ _ _ => Unit,Unit⟩

/-- The table has the second definition, and no name is from bitcode. -/
instance : Calls Unit where
  function0 _ _ h := ok h
  function1 _ f := ok (.Ok (),f)
  function2 _ _ h := ok h
  function3 _ _ _ := ok ()
  function4 _ _ := ok (some (1#usize,0#usize))
  function5 _ z r := ok (none,.Serial [(z,r)])
  function6 _ _ _ _ := ok true
  function7 _ _ _ _ _ _ _ _ := ok false

def vec {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α := .from l h
def slice {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : Slice α := .from l h

def symbol (flags : Std.U32) : bald_wasm_object.object.Symbol where
  kind := 1#u8
  flags := flags
  index := 0#u32
  offset := 0#u64
  size := 0#u64
  alignment := 0#u32
  «name» := toStr "a"

/-- An object with one symbol for data. -/
def object (flags : Std.U32) : bald_wasm_object.object.Object where
  file := slice []
  lazy := false
  shared_weak := vec []
  suspensions := vec []
  import_constraints := vec []
  lazy_offers := vec []
  weak_offers := vec []
  redirected_imports := vec []
  relocations := .Compact (vec [])
  direct_calls := ()
  initializer_symbols := ()
  «name» := ""
  origins := []
  memory64 := false
  type_info := ()
  imports := vec []
  globals := vec []
  tables := vec []
  table_types := vec []
  defined_globals := vec []
  global_types := vec []
  global_refs := vec []
  tag_imports := vec []
  tags := vec []
  discarded_tags := vec []
  functions := vec []
  code := vec []
  code_ref_funcs := false
  custom_type_relocs := false
  data := vec []
  data_passive := vec []
  runtime_data_segments := vec []
  code_data_refs := vec []
  elements := vec []
  runtime_element_segments := false
  code_element_refs := vec []
  data_names := vec []
  data_strings := vec []
  symbols := vec [symbol flags]
  symbol_ranks := vec []
  symbol_end_rank := none
  constructors := vec []
  comdats := vec []
  rejected_comdats := ()
  features := vec []
  exports := vec []
  export_names := ()
  custom := vec []
  producers := vec []
  debug_names := ()

def rules : winner.Rules := ⟨false,(),slice []⟩

def result {α : Type _} {β : Type} (m : Result α) (f : α → β) : Option β :=
  match m.match with
  | .ok x => some (f x)
  | _ => none

/-- Which file keeps the name, if that is clear. -/
def fight (flags : Std.U32) : Option (Option Nat) :=
  result (winner.ordinary_winner (slice [object flags,object flags]) rules (0#usize,0#usize) (1#usize,0#usize)) fun r => r.map (·.1.val)

/-- Of two weak definitions, the first stays. -/
def WinnerFirst := fight 1#u32
/-- Two strong ones are for the diagnostics. -/
def WinnerStrong := fight 0#u32

/-- A definition that no COMDAT group takes away gets into the table. -/
def WinnerGone : Option Nat :=
  result (winner.record_definition (vec []) 0#usize (slice [object 1#u32]) rules (0#usize,0#usize)) (·.2.val.length)

/-- Whether the definition in the first file takes its name from the second. -/
def kept (flags : Std.U32) : Option Bool :=
  result (winner.keep_first_definitions (slice [object flags,object 1#u32]) rules (.Serial []) (slice [(0#usize,0#usize)])) fun
    | .Serial l => !l.isEmpty
    | _ => false

/-- An equally strong one does. -/
def WinnerKept := kept 1#u32
/-- One that counts does. -/
def WinnerDropped := kept 0#u32

end WasmWinnerCases
