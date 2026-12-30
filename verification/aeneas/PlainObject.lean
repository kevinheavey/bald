import Aeneas
import LinkBytes
import WasmLinkSays
import WasmValueOf

/-! How Bald's records read as `WasmLink.Plain.Object`. Every translation has types of its own with the same fields, so this is a command that makes the definitions
for the one that is open. It asks for the relocations of a chunk, since translations differ in how a proof gets at them. -/
open Aeneas Aeneas.Std Result

set_option hygiene false in
/-- `plain_object records` defines `said`, which reads Bald's `Object` as a plain one. `records o c` are the relocations of the chunk `c` of `o`. -/
macro "plain_object" records:term : command => `(
  /-- The kinds of symbols as object files number them. -/
  def kindOf (k : Std.U8) : Option WasmLink.SymbolKind :=
    match k.val with | 0 => some .func | 1 => some .data | 2 => some .global | 3 => some .section_ | 4 => some .tag | 5 => some .table | _ => none

  /-- Names are read byte by byte, as the Lean linker does. -/
  def nameOf (s : Str) : String := CoreLink.spell (LinkBytes.bytes s.val)

  def fixup (r : bald_wasm_object.object.Reloc) : WasmLink.Fixup :=
    { offset := r.offset.val, kind := r.kind.val, target := if r.kind = 6#u8 then .type r.index.val else .symbol r.index.val, addend := r.addend.val }

  /-- The relocations of a chunk. -/
  def recordsOf : bald_wasm_object.object.Object → bald_wasm_object.object.Chunk → List bald_wasm_object.object.Reloc := $records

  def plainChunk (o : bald_wasm_object.object.Object) (c : bald_wasm_object.object.Chunk) : WasmLink.Plain.Chunk where
    bytes := LinkBytes.bytes c.bytes.val
    fixups := (recordsOf o c).map fixup
    align := UScalar.val (ty := .U8) c.alignment_and_flags % 128
    tabled := (UScalar.val (ty := .U8) c.alignment_and_flags).testBit 7
    retain := c.retain
    threadLocal := c.tls
    grouped := c.grouped
    discarded := c.discarded

  def plainSymbol (s : bald_wasm_object.object.Symbol) : WasmLink.Plain.Symbol :=
    ⟨kindOf s.kind,s.flags.val,s.index.val,s.offset.val,s.size.val,nameOf s.name⟩

  def plainImport (item : Std.U32 → WasmLink.External) (i : bald_wasm_object.object.Import) : WasmLink.Import := ⟨nameOf i.module,nameOf i.name,item i.ty⟩

  def plainPart (e : bald_wasm_object.object.ComdatKind × Std.U32) : Option WasmLink.Part :=
    match e.1 with | .Function => some (.func e.2.val) | .Data => some (.data e.2.val) | .Custom => some (.custom e.2.val) | _ => none

  /-- What Bald's object says. -/
  def said (o : bald_wasm_object.object.Object) : WasmLink.Plain.Object where
    functionImports := o.imports.val.map (plainImport fun t => .func t.val)
    globalImports := o.globals.val.map (plainImport fun t => .global (WasmValues.global t))
    tagImports := o.tag_imports.val.map (plainImport fun t => .tag t.val)
    tableImports := o.tables.val.map fun i => (nameOf i.module,nameOf i.name)
    tables := o.table_types.val.map fun t => ⟨WasmValues.value t.element,t.minimum.val,t.maximum.map (·.val),t.wide⟩
    functions := o.functions.val.map (·.val)
    tags := o.tags.val.map (·.val)
    discardedTags := o.discarded_tags.val
    globalTypes := o.global_types.val.map WasmValues.global
    code := o.code.val.map (plainChunk o)
    data := o.data.val.map (plainChunk o)
    globals := o.defined_globals.val.map (plainChunk o)
    names := o.data_names.val.map nameOf
    strings := o.data_strings.val
    passive := o.data_passive.val
    symbols := o.symbols.val.map plainSymbol
    comdats := o.comdats.val.map fun c => (nameOf c.name,c.entries.val.map plainPart)
    constructors := o.constructors.val.map fun c => (c.1.val,c.2.val)
    exports := o.exports.val.map fun e => (CoreLink.named e.1,e.2.val)
    custom := o.custom.val.map fun c => (CoreLink.named c.name,c.section.val,plainChunk o c.chunk))
