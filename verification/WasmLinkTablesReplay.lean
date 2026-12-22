import WasmLinkTablesCustom
import WasmLinkTablesTypes

/-! Run the writers and readers of WebAssembly tables on files. Used by
`wasm_link_tables.py`. -/
open CoreLink WasmLink WasmLink.Tables

/-- Read one of the custom sections with a writer and write it again. -/
def again (s : Custom) : Result Custom := label s.name do
  match s.name with
  | "name" => names.custom s.name (← names.get s.data)
  | "dylink.0" => dylink.custom s.name (← dylink.get s.data)
  | "target_features" => targetFeatures.custom s.name (← targetFeatures.get s.data)
  | "producers" => producers.custom s.name (← producers.get s.data)
  | _ => return s

/-- Read a module and write it from its tables. -/
def rewrite (b : ByteArray) : Result ByteArray := do
  let m ← decode b
  encode { m with customs := ← m.customs.mapM again }

/-- The lengths at which the start of a module is a module by itself. -/
def prefixes (b : ByteArray) : List Nat :=
  (List.range b.size).filter fun n => (decode (b.extract 0 n)).isOk

def constant? (e : Expr) : String :=
  match constants.block.get e with
  | .ok is => toString (repr is)
  | .error e => e

/-- What the reader finds, for comparison with other tools. -/
def describe (b : ByteArray) : Result (List String) := do
  let ⟨m, info⟩ ← view b
  let known ← names.among "name" m.customs
  return [s!"types {m.types.size}", s!"imports {m.imports.size}", s!"functions {m.functions.size}"]
    ++ (m.exports.toList.map fun e => s!"export {e.name} {e.index}")
    ++ (m.elements.toList.map fun e => s!"elements {e.items.size}")
    ++ (m.data.toList.map fun d => match d.placement with
      | .active i e => s!"data {d.bytes.size} in {i} at {constant? e}"
      | _ => s!"data {d.bytes.size} passive")
    ++ (match known with
      | some n => n.functions.toList.map fun (i, name) => s!"name {i} {name}"
      | none => [])
    ++ (match info with
      | some d => s!"memory {d.memorySize} align {d.memoryAlign} table {d.tableSize}" ::
          d.needed.map fun lib => s!"needed {lib}"
      | none => [])

/-! A module made from nothing, with every section and every kind of
segment, as a linker would make it. -/

def binary : FuncType := ⟨[.i32, .i32], [.i32]⟩
def unary : FuncType := ⟨[.i32], [.i32]⟩
def nothing : FuncType := ⟨[], []⟩

/-- Two input files that share types in a different order. -/
def inputTypes : List (Array FuncType) := [#[binary, nothing, unary], #[unary, binary, unary]]

def body (code : List UInt8) : ByteArray := (0 :: code).toByteArray

def sample : Result ByteArray := do
  let (types, places) ← mergeTypes inputTypes
  let place (file type : Nat) := (places.getD file #[]).getD type 1000
  let i32 (n : Int) := expression [.i32 n]
  let wide : Limits := ⟨1, some 300, false, false, none⟩
  let table (element : ValType) (min : Nat) : TableType := ⟨element, ⟨min, some 200, false, false, none⟩⟩
  let m : Module := {
    types
    imports := #[⟨"env", "report", .func (place 1 0)⟩, ⟨"env", "base", .global ⟨.i32, false⟩⟩]
    functions := #[
      /- add: both arguments and the global. -/
      ⟨place 0 0, body [0x20, 0, 0x20, 1, 0x6a, 0x23, 1, 0x6a, 0x0b]⟩,
      /- call: argument 0 through entry 130 of the table. -/
      ⟨place 1 2, body [0x20, 0, 0x41, 0x82, 0x01, 0x11, .ofNat (place 0 2), 0, 0x0b]⟩,
      /- double, called through the table. -/
      ⟨place 0 2, body [0x20, 0, 0x41, 1, 0x74, 0x0b]⟩,
      /- copy: the passive segment to address 512. -/
      ⟨place 0 1, body [0x41, 0x80, 0x04, 0x41, 0, 0x41, 3, 0xfc, 8, 1, 0, 0x0b]⟩,
      /- start: add one to the counter. -/
      ⟨place 0 1, body [0x23, 2, 0x41, 1, 0x6a, 0x24, 2, 0x0b]⟩]
    tables := #[table nullableFunctionType 140, table (.ref true (-17)) 5]
    memories := #[wide]
    tags := #[place 0 1]
    globals := #[⟨⟨.i32, false⟩, i32 (-65)⟩, ⟨⟨.i32, true⟩, i32 41⟩, ⟨⟨.i64, false⟩, expression [.i64 (-2^63)]⟩,
      ⟨⟨.f64, false⟩, expression [.f64 0x4059000000000000]⟩, ⟨⟨.v128, false⟩, expression [.v128 (2^127+1)]⟩,
      ⟨⟨nullableFunctionType, false⟩, functionRef 3⟩, ⟨⟨.i32, false⟩, expression [.global 0]⟩]
    exports := #[⟨"add", .func, 1⟩, ⟨"call", .func, 2⟩, ⟨"copy", .func, 4⟩, ⟨"table", .table, 0⟩,
      ⟨"memory", .memory, 0⟩, ⟨"counter", .global, 2⟩, ⟨"least", .global, 3⟩, ⟨"hundred", .global, 4⟩,
      ⟨"function", .global, 6⟩, ⟨"copied base", .global, 7⟩, ⟨"tag", .tag, 0⟩]
    start := some 5
    elements := #[
      ⟨.active 0 (i32 130), functionType, #[functionRef 3]⟩,
      ⟨.active 0 (i32 0), nullableFunctionType, #[expression [.refNull (-16)], functionRef 1]⟩,
      ⟨.active 1 (i32 0), .ref true (-17), #[expression [.refNull (-17)]]⟩,
      ⟨.passive, functionType, #[functionRef 2]⟩, ⟨.passive, nullableFunctionType, #[functionRef 2]⟩,
      ⟨.declared, functionType, #[functionRef 3]⟩, ⟨.declared, nullableFunctionType, #[functionRef 3]⟩]
    data := #[⟨.active 0 (i32 1024), "hello".toUTF8⟩, ⟨.passive, "abc".toUTF8⟩]
    customs := #[
      ← names.custom "name" { module := some "sample", functions := #[(1, "add"), (2, "call"), (4, "copy")],
                              locals := #[(1, #[(0, "left"), (1, "right")])], globals := #[(2, "counter")],
                              data := #[(0, ".rodata"), (1, ".data")] },
      ← producers.custom "producers" [("processed-by", [("Lean", "4")])],
      ← targetFeatures.custom "target_features" [('+', "bulk-memory"), ('+', "simd128")]] }
  encode m

def main : List String → IO Unit
  | ["rewrite", input, output] => do IO.FS.writeBinFile output (← CoreLink.get (rewrite (← IO.FS.readBinFile input)))
  | ["describe", input] => do (← CoreLink.get (describe (← IO.FS.readBinFile input))).forM IO.println
  | ["prefixes", input] => do IO.println (prefixes (← IO.FS.readBinFile input))
  | ["sample", output] => do IO.FS.writeBinFile output (← CoreLink.get sample)
  | _ => throw (IO.userError "usage: rewrite IN OUT | describe IN | prefixes IN | sample OUT")
