import WasmParse

/-! Symbol tables, relocations and sections at the borders of what Bald accepts. -/
open Aeneas Aeneas.Std Result bald_wasm_parse
namespace WasmParseCases

abbrev Import := bald_wasm_object.object.Import

def import_ (m n : Str) : Import := ⟨m,n,0#u32⟩
def imports (l : List Import) (h : l.length ≤ 8 := by decide) : Slice Import := .from l (by scalar_tac)

def segment : bald_wasm_object.object.Chunk where
  bytes := .from [1#u8,2#u8,3#u8,4#u8] (by simp; scalar_tac)
  start := 0#u32
  alignment_and_flags := 0#u8
  retain := false
  relocs := { start := 0#usize, «end» := 0#usize }
  grouped := false
  discarded := false
  tls := false

/-- Two imported functions, of which the second has a module of its own, and one of each other kind. The file defines one of each itself.
Its only data segment has four bytes. -/
def tables : symbols.Tables where
  functions := { imports := imports [import_ (toStr "env") (toStr "f"),import_ (toStr "m") (toStr "g")], defined := 1#usize, base := 0#usize }
  globals := { imports := imports [import_ (toStr "env") (toStr "h")], defined := 1#usize, base := 2#usize }
  tags := { imports := imports [import_ (toStr "env") (toStr "t")], defined := 1#usize, base := 3#usize }
  tables := { imports := imports [import_ (toStr "env") (toStr "u")], defined := 1#usize, base := 4#usize }
  segments := .from [segment] (by simp; scalar_tac)
  memory64 := false
  sections := 201#usize

/-- Index, offset and size of each symbol, and which of them fix their import. -/
def read (bytes : List Std.U8) (h : bytes.length ≤ 100 := by decide) : Option (List (Nat × Nat × Nat) × List Nat) :=
  match (symbols.read_table { bytes := .from bytes (by scalar_tac), pos := 0#usize } tables 5#usize).match with
  | .ok (.Ok y,_) => some (y.rows.val.map fun s => (s.index.val,s.offset.val,s.size.val),y.import_constraints.val.map (·.val))
  | _ => none

/-- The first function and the first global, named by their imports. -/
def SymbolMark := read [2#u8, 0#u8,16#u8,0#u8, 2#u8,16#u8,0#u8]
/-- One function twice. -/
def SymbolTwice := read [2#u8, 0#u8,16#u8,0#u8, 0#u8,16#u8,0#u8]
/-- A function after the last one. -/
def SymbolIndex := read [1#u8, 0#u8,0#u8,3#u8,1#u8,97#u8]
/-- An imported function of another module. -/
def SymbolModule := read [1#u8, 0#u8,16#u8,1#u8]
/-- A variable at the end of its segment. -/
def SymbolEnd := read [1#u8, 1#u8,0#u8,1#u8,97#u8,0#u8,4#u8,9#u8]
/-- A common symbol with an alignment of 2^32. -/
def SymbolCommon := read [1#u8, 1#u8,3#u8,1#u8,97#u8,4#u8,32#u8]
/-- An undefined local function. -/
def SymbolLocal := read [1#u8, 0#u8,18#u8,0#u8]
/-- An undefined weak tag. -/
def SymbolWeak := read [1#u8, 4#u8,17#u8,0#u8]
/-- A section symbol for section 200, in two bytes. -/
def SymbolSection := read [1#u8, 3#u8,2#u8,200#u8,1#u8]
/-- A function with a name of two bytes, and a section symbol after it. -/
def SymbolName := read [2#u8, 0#u8,0#u8,2#u8,2#u8,97#u8,98#u8, 3#u8,2#u8,1#u8]

/-! Two function bodies: the first has seven bytes and a `ref.func`, the second 14 and starts at byte 9 of the section. -/

def item (start : Std.U32) (bytes : List Std.U8) (h : bytes.length ≤ 100 := by decide) : bald_wasm_object.object.Chunk :=
  { segment with start, bytes := .from bytes (by scalar_tac) }

def bodies : Slice bald_wasm_object.object.Chunk := .from
  [item 1#u32 [0xd2#u8,128#u8,128#u8,128#u8,128#u8,0#u8,11#u8],
    item 9#u32 [0x41#u8,128#u8,128#u8,128#u8,0#u8,128#u8,128#u8,128#u8,128#u8,0#u8,0#u8,0#u8,0#u8,0#u8]] (by simp; scalar_tac)

def target (kind : Std.U8) : bald_wasm_object.object.Symbol :=
  { kind, flags := 0#u32, index := 0#u32, offset := 0#u64, size := 0#u64, alignment := 0#u32, «name» := toStr "" }

/-- A function, a variable and a global. -/
def targets : Slice bald_wasm_object.object.Symbol := .from [target 0#u8,target 1#u8,target 2#u8] (by simp; scalar_tac)

def narrow : bald_wasm_object.object.relocations.Representation Unit bald_wasm_object.object.relocations.Compact where
  corecloneCloneInst := { clone := ok }
  encode := bald_wasm_object.object.relocations.Narrow.Insts.Bald_wasm_objectObjectRelocationsRepresentationCompact.encode
  finish := fun _ => fail .panic

/-- Offset, index and addend of each record, the flags and records of both functions, and whether there is a `ref.func`. -/
def relocs (bytes : List Std.U8) (h : bytes.length ≤ 100 := by decide) : Option (List (Nat × Nat × Int) × List (Nat × Nat × Nat) × Bool) :=
  match (bald_wasm_input_relocs.input_relocs.decode_section narrow { bytes := .from bytes (by scalar_tac), pos := 0#usize } targets 2#usize 10#u8
      0#usize bodies { records := .new _, overlap := false, extra_runs := .new _, code_ref_funcs := false, custom_type_relocs := false }).match with
  | .ok (.Ok true,_,chunks,out) => some (out.records.val.map fun r => (r.offset.val,r.index.val,r.addend.val),
      chunks.val.map fun c => (c.alignment_and_flags.val,c.relocs.start.val,c.relocs.end.val),out.code_ref_funcs)
  | _ => none

/-- One relocation in the first function and two in the second, of which the last has the addend -1. -/
def RelocThree := relocs [3#u8, 0#u8,2#u8,0#u8, 1#u8,14#u8,0#u8, 5#u8,19#u8,1#u8,127#u8]
/-- The operand of the `ref.func`. -/
def RelocRef := relocs [1#u8, 0#u8,2#u8,0#u8]
/-- A number in the second function. -/
def RelocOffset := relocs [1#u8, 1#u8,14#u8,0#u8]
/-- A field that begins with its function, after none. -/
def RelocStart := relocs [1#u8, 2#u8,9#u8,0#u8]
/-- A field of four bytes that ends one byte after its function. -/
def RelocEnd := relocs [1#u8, 2#u8,5#u8,0#u8]
/-- A field whose first byte ends its number. -/
def RelocPadded := relocs [1#u8, 0#u8,9#u8,0#u8]
/-- An index of a global in four bytes, which may be that of an entry of the global offset table. -/
def RelocTable := relocs [1#u8, 13#u8,19#u8,1#u8]
/-- The type after the last one. -/
def RelocType := relocs [1#u8, 6#u8,14#u8,2#u8]
/-- An index of a global that names a global. -/
def RelocKind := relocs [1#u8, 7#u8,14#u8,2#u8]
/-- An addend of 2^31. -/
def RelocWide := relocs [1#u8, 16#u8,14#u8,1#u8,128#u8,128#u8,128#u8,128#u8,8#u8]

/-- Whether these relocations can overlap. -/
def overlap (bytes : List Std.U8) (h : bytes.length ≤ 100 := by decide) : Option Bool :=
  match (bald_wasm_input_relocs.input_relocs.decode_section narrow { bytes := .from bytes (by scalar_tac), pos := 0#usize } targets 2#usize 10#u8
      0#usize bodies { records := .new _, overlap := false, extra_runs := .new _, code_ref_funcs := false, custom_type_relocs := false }).match with
  | .ok (.Ok true,_,_,out) => some out.overlap
  | _ => none

/-- Two fields of four bytes, one right after the other. -/
def RelocClear := overlap [2#u8, 2#u8,10#u8,0#u8, 2#u8,14#u8,0#u8]

/-! Whole sections. -/

def reader (bytes : List Std.U8) (h : bytes.length ≤ 100) : bald_wasm_binary.binary.Reader :=
  { bytes := .from bytes (by scalar_tac), pos := 0#usize }

def accepted {α β γ : Type} (run : Result (core.result.Result α anyhow.Error × β)) (f : α → γ) : Option γ :=
  match run.match with
  | .ok (.Ok y,_) => some (f y)
  | _ => none

/-- Where the bodies of two functions start. The second has two local variables. -/
def SectionBodies := accepted (bald_wasm_object_sections.bodies (reader [2#u8, 2#u8,0#u8,11#u8, 4#u8,1#u8,2#u8,0x7f#u8,11#u8] (by decide)))
  fun v => v.val.map fun c => (c.start.val,c.bytes.val.length)

/-- An active, a passive and another active segment with one byte each: where the bytes start, and which is passive. -/
def SectionSegments := accepted (bald_wasm_object_sections.segments (reader [3#u8, 0#u8,0x41#u8,0#u8,11#u8,1#u8,7#u8, 1#u8,1#u8,7#u8,
    2#u8,0#u8,0x41#u8,0#u8,11#u8,1#u8,7#u8] (by decide)) false)
  fun o => (o.chunks.val.map (·.start.val),o.passive.val)

/-- The same section with an address of 64 bits. -/
def SectionOffset := accepted (bald_wasm_object_sections.segments (reader [1#u8, 0#u8,0x42#u8,0#u8,11#u8,1#u8,7#u8] (by decide)) true) fun o => o.chunks.val.map (·.start.val)

/-- An address that is a sum. -/
def SectionAddress := accepted (bald_wasm_object_sections.segments (reader [1#u8, 0#u8,0x41#u8,1#u8,0x41#u8,2#u8,0x6a#u8,11#u8,1#u8,7#u8] (by decide)) false) fun o => o.chunks.val.map (·.start.val)

/-- Alignment, name length and flags of a segment. -/
def info (flags : Std.U8) : Option (List (Nat × Bool × Bool × Bool)) :=
  match (bald_wasm_object_sections.segment_info (reader [1#u8, 1#u8,97#u8,3#u8,flags] (by simp)) (.from [segment] (by simp; scalar_tac)) false).match with
  | .ok (.Ok (_,strings),_,chunks) => some ((chunks.val.zip strings.val).map fun (c,s) => (c.alignment_and_flags.val,s,c.tls,c.retain))
  | _ => none

def InfoThread := info 2#u8
def InfoRetain := info 4#u8
def InfoStrings := info 1#u8

/-- A function, a memory, a tag and a global. -/
def ParseImports := accepted (bald_wasm_object_sections.imports (reader [4#u8, 1#u8,97#u8,1#u8,98#u8,0#u8,5#u8, 0#u8,0#u8,2#u8,4#u8,1#u8, 0#u8,0#u8,4#u8,0#u8,6#u8,
    0#u8,0#u8,3#u8,0x7f#u8,1#u8] (by decide)))
  fun o => (o.functions.val.map (·.ty.val),o.globals.val.map (·.ty.val),o.tags.val.map (·.ty.val),o.memory)

/-- The type of a reference to the third function type. -/
def SectionValue := accepted (bald_wasm_value_types.read_value (reader [0x64#u8,2#u8] (by decide))) (·.val)

/-- Two constructors. -/
def SectionConstructors := accepted (bald_wasm_object_sections.constructors (reader [2#u8, 9#u8,1#u8, 100#u8,0#u8] (by decide)))
  fun v => v.val.map fun x => (x.1.val,x.2.val)

/-- One group with a function, a segment and the custom section 1. -/
def SectionGroups := accepted (bald_wasm_object_sections.comdats (reader [1#u8, 1#u8,97#u8,0#u8, 3#u8, 1#u8,2#u8, 0#u8,0#u8, 5#u8,1#u8] (by decide))
    { data := 1#usize, functions := ⟨2#usize,1#usize⟩, globals := ⟨0#usize,0#usize⟩, tags := ⟨0#usize,0#usize⟩, sections := .from [10#u8,0#u8] (by simp; scalar_tac) })
  fun v => v.val.map fun g => g.entries.val.map fun e => (match e.1 with | .Data => 0 | .Function => 1 | .Global => 2 | .Tag => 3 | .Custom => 5,e.2.val)

/-- A type section and a custom section, after the header. -/
def framed : Option bald_wasm_object_sections.Frames :=
  match (bald_wasm_object_sections.frames (.from [1#u8,1#u8,7#u8, 0#u8,2#u8,8#u8,9#u8] (by simp; scalar_tac))).match with
  | .ok (.Ok f) => some f
  | _ => none

def FrameId := framed.map fun f => (f.ids.val.map (·.val),f.bodies.val.map (·.val.map (·.val)))
/-- The contents of the type section. -/
def FrameKnown := framed.bind fun f => match (bald_wasm_object_sections.Frames.known f 1#u8).match with | .ok (some b) => some (b.val.map (·.val)) | _ => none
/-- Two memories, of which the first is 64-bit. -/
def FrameMemory := accepted (bald_wasm_object_sections.memory (reader [2#u8, 4#u8,1#u8, 0#u8,1#u8] (by decide))) id

def constants (bytes : List Std.U8) (h : bytes.length ≤ 100 := by decide) := accepted (bald_wasm_object_sections.globals (reader bytes h))
  fun o => o.references.val.map (·.val.map fun a => (a.start.val,a.end.val,a.kind.val,a.index.val))

/-- A global with the value of global 5. -/
def ConstantPlace := constants [1#u8, 0x7f#u8,0#u8, 0x23#u8,5#u8,11#u8]
/-- A null of the first type of the file. -/
def ConstantType := constants [1#u8, 0x63#u8,0#u8,0#u8, 0xd0#u8,0#u8,11#u8]

/-- An imported memory with addresses of 64 bits. -/
def ModuleWide := match (bald_wasm_object_sections.module ⟨.from [2#u8] (by simp; scalar_tac),
    .from [.from [1#u8, 1#u8,97#u8,1#u8,98#u8,2#u8,4#u8,1#u8] (by simp; scalar_tac)] (by simp; scalar_tac)⟩).match with
  | .ok (.Ok o) => some o.memory64
  | _ => none

/-- An object with one segment, and nothing else. -/
def object : bald_wasm_object.object.Object where
  file := .from [] (by simp)
  lazy := false
  shared_weak := .new _
  suspensions := .new _
  import_constraints := .new _
  lazy_offers := .new _
  weak_offers := .new _
  redirected_imports := .new _
  relocations := .Compact (.new _)
  direct_calls := none
  initializer_symbols := none
  «name» := ""
  origins := []
  memory64 := false
  type_info := ⟨.new _,.new _,false⟩
  imports := .new _
  globals := .new _
  tables := .new _
  table_types := .new _
  defined_globals := .new _
  global_types := .new _
  global_refs := .new _
  tag_imports := .new _
  tags := .new _
  discarded_tags := .new _
  functions := .new _
  code := .new _
  code_ref_funcs := false
  custom_type_relocs := false
  data := .from [segment] (by simp; scalar_tac)
  data_passive := .new _
  runtime_data_segments := .new _
  code_data_refs := .new _
  elements := .new _
  runtime_element_segments := false
  code_element_refs := .new _
  data_names := .new _
  data_strings := .new _
  symbols := .new _
  symbol_ranks := .new _
  symbol_end_rank := none
  constructors := .new _
  comdats := .new _
  rejected_comdats := []
  features := .new _
  exports := .new _
  export_names := none
  custom := .new _
  producers := .new _
  debug_names := .Sparse []

/-- A linking section that names the segment, which has strings. -/
def LinkingNames :=
  match (parse.linking_section (.from [2#u8, 5#u8,5#u8, 1#u8, 1#u8,97#u8,0#u8,1#u8] (by simp; scalar_tac)) (.from [11#u8,0#u8] (by simp; scalar_tac)) object).match with
  | .ok (.Ok _,o) => some o.data_strings.val
  | _ => none


/-! All relocations of a file with a code section, a data section, two custom sections that Bald keeps, and one that it does not. -/

def custom (section_ : Std.Usize) : bald_wasm_object.object.Custom := { «name» := "", «section» := section_, chunk := segment }

def file : bald_wasm_object.object.Object :=
  { object with code := ⟨bodies⟩, symbols := ⟨targets⟩, custom := .from [custom 2#usize,custom 3#usize] (by simp; scalar_tac) }

/-- The records of each function, segment and custom section, the offset, index and addend of each record, and whether there is a `ref.func`. -/
def list (bytes : List Std.U8) (h : bytes.length ≤ 100 := by decide) :
    Option (List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat × Int) × Bool) :=
  match (bald_wasm_input_relocs.input_relocs.read_relocations file (.from [10#u8,11#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac))
      (.from [.from bytes (by scalar_tac)] (by simp; scalar_tac))).match with
  | .ok (.Ok _,o) =>
    let spans (l : List bald_wasm_object.object.Chunk) := l.map fun c => (c.relocs.start.val,c.relocs.end.val)
    some (spans o.code.val,spans o.data.val,spans (o.custom.val.map (·.chunk)),(match o.relocations with
      | .Compact v => v.val.map fun r => (r.offset.val,r.index.val,r.addend.val)
      | .Wide v => v.val.map fun r => (r.offset.val,r.index.val,r.addend.val)),o.code_ref_funcs)
  | _ => none

/-- The offset of a function in the second custom section. -/
def ListKept := list [3#u8, 1#u8, 8#u8,0#u8,0#u8,0#u8]
/-- The same in the section that Bald does not keep. -/
def ListUnkept := list [4#u8, 1#u8, 8#u8,0#u8,0#u8,0#u8]
/-- The operand of a `ref.func`. -/
def ListRef := list [0#u8, 1#u8, 0#u8,2#u8,0#u8]
/-- Two addresses in the second function, the last with an addend of 2^31. -/
def ListAgain := list [0#u8, 2#u8, 5#u8,9#u8,1#u8,0#u8, 16#u8,14#u8,1#u8,128#u8,128#u8,128#u8,128#u8,8#u8]

/-! A whole file. What the arbitrary functions of the translation read, it does not have. -/

instance : Foreign Unit := ⟨⟩
instance : Calls Unit where
  function0 _ := ok (.Err ())
  function1 _ := ok false
  function2 _ _ := ok (.Ok ())
  function3 _ v := ok (.Ok (),v)
  function4 _ v := ok (.Ok (),v)
  function5 _ v w := ok (.Ok (),v,w)
  function6 _ := ok (.Ok object.type_info)
  function7 _ := ok (.Ok (.new _))
  function8 _ _ := ok (.Ok (.new _))
  function9 _ _ := ok (.Ok ())
  function10 _ _ := ok false
  function11 _ _ _ := ok (.Ok (.new _))
  function12 v _ _ := ok ⟨v⟩
  function13 _ := ok (.Ok ())
  function14 _ := ok (.Ok ())
  function15 _ := ok (.Ok ())
  function16 _ _ := ok (.Ok (.Sparse []))
  function17 _ := ok (.Ok ())

/-- An object with an imported function, one of its own, a variable in a segment with the name `.tdata`, and a section `.a`. -/
def bytes : Slice Std.U8 := .from [0#u8,97#u8,115#u8,109#u8,1#u8,0#u8,0#u8,0#u8,1#u8,4#u8,1#u8,96#u8,0#u8,0#u8,2#u8,9#u8,1#u8,3#u8,101#u8,110#u8,118#u8,1#u8,102#u8,0#u8,0#u8,3#u8,2#u8,1#u8,0#u8,10#u8,4#u8,1#u8,2#u8,0#u8,11#u8,11#u8,7#u8,1#u8,0#u8,65#u8,0#u8,11#u8,1#u8,7#u8,0#u8,4#u8,2#u8,46#u8,97#u8,9#u8,0#u8,39#u8,7#u8,108#u8,105#u8,110#u8,107#u8,105#u8,110#u8,103#u8,2#u8,5#u8,10#u8,1#u8,6#u8,46#u8,116#u8,100#u8,97#u8,116#u8,97#u8,0#u8,0#u8,8#u8,16#u8,3#u8,0#u8,16#u8,0#u8,0#u8,0#u8,1#u8,1#u8,103#u8,1#u8,0#u8,1#u8,118#u8,0#u8,0#u8,1#u8] (by simp; scalar_tac)

/-- What clang 18 makes of this with `--target=wasm32 -O1 -fno-inline -matomics -mbulk-memory`:
```
extern "C" void f(int *);
_Thread_local int t = 7;
inline void g() { f(&t); }
__attribute__((constructor)) static void start() { g(); }
asm(".section .custom_section.a,\"\",@\n.byte 9\n");
``` -/
def clang : List Nat := [
  0, 97, 115, 109, 1, 0, 0, 0, 1, 136, 128, 128, 128, 0, 2, 96, 0, 0, 96, 1, 127, 0, 2, 212, 128, 128, 128, 0, 4, 3, 101, 110, 118, 15, 95, 95, 108,
  105, 110, 101, 97, 114, 95, 109, 101, 109, 111, 114, 121, 2, 0, 1, 3, 101, 110, 118, 10, 95, 95, 116, 108, 115, 95, 98, 97, 115, 101, 3, 127, 1, 3,
  101, 110, 118, 1, 102, 0, 1, 3, 101, 110, 118, 25, 95, 95, 105, 110, 100, 105, 114, 101, 99, 116, 95, 102, 117, 110, 99, 116, 105, 111, 110, 95,
  116, 97, 98, 108, 101, 1, 112, 0, 0, 3, 131, 128, 128, 128, 0, 2, 0, 0, 12, 129, 128, 128, 128, 0, 1, 10, 160, 128, 128, 128, 0, 2, 8, 0, 16, 130,
  128, 128, 128, 0, 11, 21, 0, 35, 128, 128, 128, 128, 0, 65, 128, 128, 128, 128, 0, 106, 16, 128, 128, 128, 128, 0, 11, 11, 138, 128, 128, 128, 0, 1,
  0, 65, 0, 11, 4, 7, 0, 0, 0, 0, 131, 128, 128, 128, 0, 1, 97, 9, 0, 227, 128, 128, 128, 0, 7, 108, 105, 110, 107, 105, 110, 103, 2, 8, 166, 128,
  128, 128, 0, 5, 0, 2, 1, 10, 95, 90, 76, 53, 115, 116, 97, 114, 116, 118, 0, 5, 2, 5, 95, 90, 49, 103, 118, 2, 16, 0, 1, 132, 2, 1, 116, 0, 0, 4, 0,
  16, 0, 5, 140, 128, 128, 128, 0, 1, 8, 46, 116, 100, 97, 116, 97, 46, 116, 2, 2, 6, 133, 128, 128, 128, 0, 1, 255, 255, 3, 0, 7, 139, 128, 128, 128,
  0, 1, 5, 95, 90, 49, 103, 118, 0, 1, 1, 2, 0, 154, 128, 128, 128, 0, 10, 114, 101, 108, 111, 99, 46, 67, 79, 68, 69, 4, 4, 0, 4, 1, 7, 13, 2, 21,
  19, 3, 0, 0, 26, 4, 0, 184, 128, 128, 128, 0, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45,
  98, 121, 1, 12, 85, 98, 117, 110, 116, 117, 32, 99, 108, 97, 110, 103, 17, 49, 56, 46, 49, 46, 51, 32, 40, 49, 117, 98, 117, 110, 116, 117, 49, 41,
  0, 194, 128, 128, 128, 0, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 4, 43, 7, 97, 116, 111, 109, 105, 99, 115, 43,
  11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 8, 115,
  105, 103, 110, 45, 101, 120, 116]

def compiled : Slice Std.U8 := .from (clang.map fun n => ⟨.ofNat 8 n⟩) (by rw [List.length_map,show clang.length = 462 by decide +kernel]; scalar_tac)

/-- The number of functions, the number and size of each custom section, and the kind, flags and index of each symbol. -/
def whole (b : Slice Std.U8 := bytes) : Option (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  match (parse.parse_checked "" b false).match with
  | .ok (.Ok o) => some (o.functions.val.length,o.custom.val.map fun c => (c.section.val,c.chunk.bytes.val.length),
      o.symbols.val.map fun s => (s.kind.val,s.flags.val,s.index.val))
  | _ => none

def WholeFunctions := whole compiled
def WholeCustom := whole
def WholeThread := whole
def WholeAny := whole
def WholeStart := whole

def table : bald_wasm_types.table_type.TableType := { element := 0x70#u32, wide := false, minimum := 0#u64, maximum := none }

def twoTables : bald_wasm_object.object.Object :=
  let tables : alloc.vec.Vec Import := .from [import_ (toStr "env") bald_wasm_types.table_type.INDIRECT] (by simp; scalar_tac)
  { object with tables, table_types := .from [table,table] (by simp; scalar_tac) }

/-- The flags of the symbol that Bald makes for the table of functions, which a file with two tables and one symbol for them leaves out. -/
def WholeTable : Option (List Nat) :=
  match (parse.check_tables twoTables 1#usize).match with
  | .ok (.Ok _,o) => some (o.symbols.val.map (·.flags.val))
  | _ => none

end WasmParseCases
