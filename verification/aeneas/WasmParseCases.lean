import WasmParse

/-! Symbol tables and relocations at the borders of what Bald accepts. -/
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

end WasmParseCases
