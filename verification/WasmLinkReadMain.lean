import WasmLinkRead

/-! Print what the reader finds in each file, for comparison with other
tools. `--bytes` adds the contents of functions and segments. Each file
gives a line with its name and then either its parts or one error. So does
each member of an archive, after a line for the archive. -/
open CoreLink WasmLink

private def hex (b : ByteArray) : String :=
  let digit (n : Nat) := (Nat.digitChar n).toUpper
  String.ofList (b.toList.flatMap fun c => [digit (c.toNat/16), digit (c.toNat%16)])

private def valName : ValType → String
  | .i32 => "I32" | .i64 => "I64" | .f32 => "F32" | .f64 => "F64" | .v128 => "V128"
  | .ref true (-16) => "FUNCREF" | .ref true (-17) => "EXTERNREF" | .ref true (-23) => "EXNREF"
  | .ref nullable heap => s!"(ref {nullable} {heap})"

private def limitsText (l : Limits) : String :=
  s!"{l.min} {l.max.elim "-" toString} {l.shared} {l.wide} {l.page.elim "-" toString}"

private def tableText (t : TableType) : String := s!"{valName t.element} {limitsText t.limits}"
private def globalText (g : GlobalType) : String := s!"{valName g.type} {g.mutable}"

private def spaceName : Space → String
  | .func => "FUNCTION" | .table => "TABLE" | .memory => "MEMORY" | .global => "GLOBAL" | .tag => "TAG"

private def placement : Placement → String
  | .active i offset => s!"active {i} {hex offset}"
  | .passive => "passive"
  | .declared => "declared"

private def externalText : External → String
  | .func t | .tag t => s!"{t}"
  | .table t => tableText t
  | .memory l => limitsText l
  | .global g => globalText g

/-- One fact on a line, with tabs between its parts. A control character in
a name is replaced by its number. -/
private def row (parts : List String) : IO Unit :=
  let clean (s : String) := if s.any (· < ' ') then
      String.join (s.toList.map fun c => if c < ' ' then s!"\\{c.toNat}" else c.toString)
    else s
  IO.println ("\t".intercalate (parts.map clean))

private def printModule (bytes : Bool) (m : Module) : IO Unit := do
  let contents (b : ByteArray) := if bytes then hex b else s!"{b.size}"
  for t in m.types do
    row ["type", ",".intercalate (t.params.map valName), ",".intercalate (t.results.map valName)]
  for i in m.imports do row ["import", i.module, i.name, spaceName i.item.space, externalText i.item]
  for t in m.tables do row ["table", tableText t]
  for l in m.memories do row ["memory", limitsText l]
  for t in m.tags do row ["tag", toString t]
  for g in m.globals do row ["global", globalText g.type, hex g.init]
  for e in m.exports do row ["export", e.name, spaceName e.space, toString e.index]
  if let some s := m.start then row ["start", toString s]
  for e in m.elements do
    row ["element", placement e.placement, valName e.type, " ".intercalate (e.items.toList.map hex)]
  for f in m.functions do row ["function", toString f.type, contents f.body]
  for d in m.data do row ["data", placement d.placement, contents d.bytes]
  for c in m.customs do row ["custom", c.name, contents c.data]

private def kindName : SymbolKind → String
  | .func => "FUNCTION" | .data => "DATA" | .global => "GLOBAL" | .section_ => "SECTION"
  | .tag => "TAG" | .table => "TABLE"

/-- Each relocation, with the bytes of the field that it applies to. -/
private def printFixups (what : String) (items : Array ByteArray) (all : Array (Array Fixup)) : IO Unit := do
  for i in [0:all.size] do
    for f in all[i]! do
      let index := match f.target with | .symbol n | .type n => n
      let field := items[i]!.extract f.offset (f.offset+(rule f.kind).elim 0 (·.field.width))
      row [what, toString i, toString f.offset, toString f.kind, toString index, toString f.addend, hex field]

private def printObject (file : ObjectFile) : IO Unit := do
  let m := file.module
  for s in file.symbols do
    let definition := match s.definition with
      | .undefined => "undefined"
      | .index n => s!"index {n}"
      | .data segment offset size => s!"data {segment} {offset} {size}"
      | .absolute address size => s!"absolute {address} {size}"
      | .custom i => s!"custom {i}"
    row ["symbol", kindName s.kind, toString s.flags, s.name, definition, s.import_.elim "-" toString]
  for s in file.segments do row ["segment", s.name, toString s.align, toString s.flags]
  printFixups "code-field" (m.functions.map (·.body)) file.code
  printFixups "data-field" (m.data.map (·.bytes)) file.data
  printFixups "custom-field" (m.customs.map (·.data)) file.custom
  for c in file.comdats do
    row ("comdat" :: c.name :: c.parts.map fun
      | .func i => s!"FUNCTION {i}"
      | .data i => s!"DATA {i}"
      | .custom i => s!"SECTION {i}")
  for (priority, symbol) in file.inits do row ["init", toString priority, toString symbol]
  for (prefix_, name) in file.features do row ["feature", s!"{prefix_}{name}"]

private def printDylink (d : Dylink) : IO Unit := do
  row ["dylink", s!"{d.memorySize} {d.memoryAlign} {d.tableSize} {d.tableAlign}"]
  for n in d.needed do row ["needed", n]
  for (n, flags) in d.exports do row ["dylink-export", n, toString flags]
  for (m, n, flags) in d.imports do row ["dylink-import", m, n, toString flags]
  for p in d.runpaths do row ["runpath", p]

private def printInput (bytes : Bool) : Input → IO Unit
  | .object file => do printModule bytes file.module; printObject file
  | .shared _ m info => do printModule bytes m; printDylink info
  | .archive _ members _ => for file in members do
      row ["file", file.path]
      printModule bytes file.module
      printObject file

def main (args : List String) : IO UInt32 := do
  let bytes := args.contains "--bytes"
  -- A finished module is neither kind of input, so it needs its own flag.
  let view := args.contains "--view"
  for path in args.filter (!·.startsWith "--") do
    row ["file", path]
    try
      if view then
        let v ← get (readView path (← IO.FS.readBinFile path))
        printModule bytes v.module
        v.dylink.forM printDylink
      else printInput bytes (← readFile path)
    catch e => row ["error", toString e]
  return 0
