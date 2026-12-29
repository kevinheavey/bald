import WasmResolution

/-! Small files on which each fault shows: two definitions of one name, and COMDAT groups. -/
open Aeneas Aeneas.Std Result bald_wasm_resolution
namespace WasmWinnerCases

instance : Foreign Unit := ⟨fun _ => Unit,Unit,Unit,Unit,Unit,fun _ _ _ => Unit,Unit⟩

/-- The table has the second definition, no name is from bitcode, and no other object has a COMDAT group. -/
instance : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ _ h := ok h
  function2 _ f := ok (.Ok (),f)
  function3 _ _ h := ok h
  function4 _ _ _ := ok ()
  function5 _ _ := ok (some (1#usize,0#usize))
  function6 _ z r := ok (none,.Serial [(z,r)])
  function7 _ _ _ _ := ok true
  function8 _ _ _ _ _ _ _ _ := ok false
  function9 _ _ _ _ _ _ := ok (true,())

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

def chunk (discarded : Bool) : bald_wasm_object.object.Chunk where
  bytes := slice []
  start := 0#u32
  alignment_and_flags := 0#u8
  retain := false
  relocs := ⟨0#usize,0#usize⟩
  grouped := false
  discarded := discarded
  tls := false

/-- An object with two functions and a tag. The first function and the tag are in a COMDAT group that nobody has yet. -/
def grouped (discarded : Bool) : bald_wasm_object.object.Object :=
  {object 0#u32 with
    code := vec [chunk discarded,chunk discarded], discarded_tags := vec [discarded]
    comdats := vec [⟨toStr "g",vec [(.Function,0#u32),(.Tag,0#u32)]⟩]}

/-- What the object has lost: its two functions and the tag. -/
def lost (discarded active : Bool) : Option (List Bool) :=
  result (comdat.select_comdats (slice [grouped discarded]) (slice [active]) ()) fun r =>
    r.1.val.flatMap fun o => o.code.val.map (·.discarded) ++ o.discarded_tags.val

def GroupsKept := lost false true
def GroupsTag := lost false true
def GroupsRefused := lost false true
/-- What an earlier selection said is forgotten. -/
def GroupsReset := lost true true
/-- Objects that aren't in the link stay as they are. -/
def GroupsActive := lost true false

end WasmWinnerCases
