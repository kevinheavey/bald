import PeLinkPlan
import PeLinkTablesUnwind

/-! Write the file that a plan describes. Nothing here has to be trusted,
since the audit reads the file again. -/
namespace PeLink.Link
open CoreLink

/-- Names of more than eight bytes go to a table of strings, at a position
that counts the four bytes for its size. -/
def longName (table : ByteArray) (name : String) : Option Nat × ByteArray :=
  let b := plain name
  if b.size ≤ 8 then (none,table) else (some (4+table.size),table ++ b ++ le 1 0)

def longNames (outputs : List Output) : List String × ByteArray :=
  outputs.foldl (init := ([],.empty)) fun (names,table) o =>
    let (at_,table) := longName table o.name
    (names ++ [(at_.map fun n => s!"/{n}").getD o.name],table)

private def pad (n : Nat) (b : ByteArray) : ByteArray := b ++ ⟨Array.replicate (n-b.size) 0⟩

/-- Give each output section with contents a place in the file. -/
def offsets (align low : Nat) : List Output → List Nat × Nat
  | [] => ([],low)
  | o::os =>
    let (rest,stop) := offsets align (low+up align o.filled) os
    ((if o.filled == 0 then 0 else low)::rest,stop)

/-- The symbol table, and the strings with its long names added. -/
def symbolTable (strings : ByteArray) (rows : List Plan.Row) : ByteArray × ByteArray :=
  rows.foldl (init := (.empty,strings)) fun (table,strings) r =>
    let (at_,strings) := longName strings r.name
    let name := match at_ with
      | some n => le 4 0 ++ le 4 n
      | none => pad 8 (plain r.name)
    (table ++ name ++ le 4 r.offset ++ le 2 r.number ++ le 2 (if r.function then 0x20 else 0) ++ le 1 r.storage ++ le 1 0,strings)

namespace Plan
variable (x : Plan)

def headerBytes (names : List String) (places : List Nat) (symbols count : Nat) : ByteArray :=
  let j := x.job
  let sum := fun (mask : Nat) => (x.outputs.toList.filter (·.flags &&& mask != 0)).foldl (fun n o => n+up j.fileAlign o.size) 0
  let m := j.target
  let word := le m.width
  let pair := fun (p : Nat × Nat) => le 2 p.1 ++ le 2 p.2
  let dos := pad 0x3c (le 2 0x5a4d) ++ le 4 0x40
  let file := join [le 4 0x4550,le 2 m.code,le 2 x.outputs.size,le 4 0,le 4 symbols,le 4 count,le 2 (optionalSize m),
    le 2 (2 + (if j.fixed then 1 else 0) + (if j.large.getD (m.width == 8) then 0x20 else 0) + (if m.width == 4 then 0x100 else 0) + if j.library then 0x2000 else 0)]
  let code := (x.outputs.toList.find? (·.flags &&& 0x20 != 0)).map (·.address)
  let image := up j.sectionAlign ((x.outputs.back?.map fun o => o.address+o.size).getD x.headerSize)
  let optional := join [le 2 (if m.width == 4 then 0x10b else 0x20b),le 2 14,le 4 (sum 0x20),le 4 (sum 0x40),le 4 (sum 0x80),le 4 (x.entry.getD 0),le 4 (code.getD 0),
    -- Only 32-bit images give the start of their data.
    if m.width == 4 then le 4 0 else .empty,word j.base,le 4 j.sectionAlign,le 4 j.fileAlign,pair (j.system.getD j.version),pair j.image,pair j.version,le 4 0,
    le 4 image,le 4 x.headerSize,le 4 0,le 2 (j.subsystem.getD 3),le 2 j.protections,
    word j.stack.1,word j.stack.2,word j.heap.1,word j.heap.2,le 4 0,le 4 16] ++
    join (x.directories.map fun d => le 4 d.1 ++ le 4 d.2)
  let rows := (x.outputs.toList.zip (names.zip places)).map fun (o,name,place) =>
    join [pad 8 (plain name),le 4 o.size,le 4 o.address,le 4 (up j.fileAlign o.filled),le 4 place,le 8 0,le 4 0,le 4 o.flags]
  join [dos,file,optional,join rows]

/-- The input section at an address, for messages. -/
def owner (a : Nat) : String :=
  ((x.parts.toList.find? fun p => p.address ≤ a && a < p.stop).map fun p => x.describe p none).getD s!"address {a}"

def write : Result ByteArray := do
  let outs := x.outputs.toList
  let (places,stop) := offsets x.job.fileAlign x.headerSize outs
  let (names,strings) := longNames outs
  let rows := x.rowsOfSymbols
  let (symbols,strings) := symbolTable strings rows
  let tail := symbols ++ le 4 (4+strings.size) ++ strings
  let long := tail.size != 4
  let header := x.headerBytes names places (if long then stop else 0) rows.length
  require (header.size ≤ x.headerSize) "the headers do not fit"
  let blank : ByteArray := ⟨Array.replicate stop 0⟩
  let position := fun (a : Nat) => match (outs.zip places).find? fun (o,_) => o.address ≤ a && a < o.address+o.size with
    | some (o,p) => (.ok (p+(a-o.address)) : Result Nat)
    | none => .error s!"address {a} is in no section"
  let mut b ← Patch.put blank 0 header
  for p in x.parts do
    if !p.section_.data.isEmpty && !x.isTable p then
      b ← Patch.put b (← position p.address) (← x.contents p)
  let mut tables := []
  if !x.rebased.isEmpty then tables := (← Tables.writeRelocations x.relocations.1 x.rebased).pieces
  if !x.job.exports.isEmpty then
    tables := tables ++ (← Tables.writeExports x.exports.1 ⟨x.job.title,← x.offers⟩).pieces
  let rows ← x.rows
  if !rows.isEmpty then
    if let some (a,_) := (rows.zip (rows.drop 1)).find? fun (a,b) => b.start < a.stop then
      throw s!"{x.owner a.start}: exception rows overlap, so Windows could miss a function's record"
    tables := tables ++ (← Tables.writeUnwind x.job.target x.exceptions.1 rows).pieces
  let handlers ← x.handlers
  if !handlers.isEmpty then
    b ← Patch.put b (← position (x.output handlerList).1) (join (handlers.map (le 4)))
  for t in tables do b ← Patch.put b (← position t.address) t.data
  return if long then b ++ tail else b

end Plan
end PeLink.Link
