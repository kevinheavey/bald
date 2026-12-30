import WasmLinkParseRelocs
import WasmLinkRead
import CoreLinkDisk

/-! Read files as Bald and as the Lean linker do, and compare: `WasmLinkParseMain FILE...`.
For each object file and archive member it checks what the proofs about Bald's parser assume, and what they conclude. -/
open CoreLink WasmLink WasmLink.Parse

def tablesOf (m : Module) (sections : Array Section) (wide : Bool) : Parse.Tables where
  imports kind := (kind.space.map fun space => (importsIn m space).toList.map fun i =>
    (m.imports[i]?).elim ("", "") fun x => (x.module, x.name)).getD []
  defined kind := (kind.space.map m.defined).getD 0
  data := m.data.toList.map (·.bytes.size)
  wide := wide
  sections := sections.size

def showsB (n : Numbered) (r : Row) (s : Symbol) : Bool :=
  r.kind == s.kind && r.flags == s.flags && (s.kind == .section_ || r.name == s.name) &&
  r.flags.testBit 4 == (s.definition == .undefined) &&
  match s.definition with
  | .undefined => (s.kind.space.bind fun space => (importsIn n.module space)[r.index]?) == s.import_
  | .index i => r.index == i
  | .data segment offset size => r.index == segment && r.offset == offset && r.size == size
  | .absolute address size => r.offset == address && r.size == size
  | .custom i => n.customs[r.index]? == some (some i)

/-- The bytes of a subsection of `linking`. -/
def subsection (m : Module) (id : UInt8) : Result (Option ByteArray) := do
  let some linking := m.customs.find? (·.name == "linking") | return none
  let (_, start) ← Codec.u32.get linking.data 0
  return (← Tables.frames.get (linking.data.extract start linking.data.size)).toList.lookup id

/-- The items of a section and the fields that each has. -/
def checkItems (name : String) (g : Get Nat) (contents : ByteArray) (bodies : Array ByteArray) (all : List Fixup)
    (found : Array (Array Fixup)) : Result Unit := do
  let starts ← itemStarts g contents bodies
  let items := (starts.toList.zip bodies.toList).map fun (start, b) => { start, size := b.size : Item }
  require (items.zip items.tail |>.all fun (a, b) => a.start+a.size ≤ b.start) s!"{name}: items overlap"
  require (items.map (·.share all) == found.toList.map (·.toList)) s!"{name}: other fields"

def check (path : String) (b : ByteArray) : Result (Nat × Nat) := label path do
  let (m, sections) ← readLayout b
  let file ← readWritten path b
  let n := number m sections
  let limits := m.memories.toList ++ m.imports.toList.filterMap fun i => match i.item with | .memory l => some l | _ => none
  let t := tablesOf m sections (limits.any (·.wide))
  if let some s ← subsection m 8 then
    let (rows, stop) ← label "Bald's reader" (table t s 0)
    require (stop == s.size) "symbols: trailing bytes"
    require (rows.length == file.symbols.size && (rows.zip file.symbols.toList).all fun (r, s) => showsB n r.row s) "symbols differ"
  let mut count := 0
  for c in m.customs do
    if c.name.startsWith "reloc." then
      let (target, p) ← Codec.u32.get c.data 0
      let (fs, stop) ← label "Bald's reader" (list (file.symbols.toList.map (·.kind)) m.types.size c.data p)
      require (stop == c.data.size) "relocations: trailing bytes"
      count := count+fs.length
      match sections[target]?, n.customs[target]? with
      | some { id := 10, contents, .. }, _ => checkItems c.name (ending Codec.blob.get id) contents (m.functions.map (·.body)) fs file.code
      | some { id := 11, contents, .. }, _ => checkItems c.name (ending Tables.dataEntry.get (·.bytes)) contents (m.data.map (·.bytes)) fs file.data
      | _, some (some i) => require ((file.custom[i]?).map (·.toList) == some fs) s!"{c.name}: other fields"
      | _, _ => throw s!"{c.name}: relocations of no section"
  return (file.symbols.size, count)

def main (paths : List String) : IO UInt32 := do
  let mut files := 0
  let mut skipped := 0
  let mut symbols := 0
  let mut fields := 0
  let mut failed := false
  for path in paths do
    let b ← IO.FS.readBinFile path
    let members ← if Archive.recognizes b then
        pure ((← (Archive.load path b : IO _)).toList.map fun f => (f.path, f.data)) else pure [(path, b)]
    for (name, data) in members do
      if data.extract 0 4 != "\x00asm".toUTF8 then skipped := skipped+1; continue
      match check name data with
      | .ok (s, f) => files := files+1; symbols := symbols+s; fields := fields+f
      | .error e => failed := true; IO.eprintln e
  IO.println s!"{files} object files, {symbols} symbols and {fields} relocations read alike, {skipped} members skipped"
  return if failed then 1 else 0
