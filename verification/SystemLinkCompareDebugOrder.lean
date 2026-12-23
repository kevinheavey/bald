import CoreLinkArchive
import SystemLinkCompareDebugFile

/-! The order of the inputs. Debug sections follow it, so a wrong guess cannot
hide an error: it only makes the check fail. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Which linker made the file. They all have the same options, but not the same
hashes, map formats and rules for archives. -/
inductive Linker where
  | bald
  | gnu
  | lld
  deriving BEq

def Linker.read : String → Check Linker
  | "bald" => .ok .bald
  | "gnu" => .ok .gnu
  | "lld" => .ok .lld
  | s => unsupported s!"linker {s}"

/-- The archive and name of a member such as `libc.a(open.o)`. -/
def archive? (name : String) : Option (String × String) :=
  if !name.endsWith ")" then none else match (name.dropEnd 1).toString.splitOn "(" with
    | [_] => none
    | parts => some (String.intercalate "(" parts.dropLast,parts.getLastD "")

namespace Order

structure Loaded where
  done : Array Nat := #[]
  seen : Std.HashSet Nat := {}
  defined : Std.HashSet Name := {}
  /-- Names that something needs, and members that could be loaded for a name. -/
  needed : Std.HashSet Name := {}
  offered : Std.HashMap Name Nat := {}

/-- Load a file, and right after it each member that it needs, in depth. -/
def load (units : Array Input) : Nat → Nat → Loaded → Loaded
  | 0, _, l => l
  | fuel+1, i, l => Id.run do
    if l.seen.contains i then return l
    let symbols := ((units[i]?).map (·.object.symbols)).getD #[]
    let mut l := {l with done := l.done.push i, seen := l.seen.insert i}
    for s in symbols do
      if !s.isLocal && s.sect != 0 then l := {l with defined := l.defined.insert s.name}
    for s in symbols do
      if s.isLocal || s.sect != 0 || s.binding == 2 || l.defined.contains s.name then continue
      l := {l with needed := l.needed.insert s.name}
      if let some j := l.offered[s.name]? then l := load units fuel j l
    return l

/-- Where each member is in its archive. -/
abbrev Ranks := Std.HashMap (String × String) Nat

def ranks (units : Array Input) : IO Ranks := do
  let mut out : Ranks := {}
  let mut seen : Std.HashSet String := {}
  for u in units do
    let some (a,_) := archive? u.name | continue
    if seen.contains a then continue
    seen := seen.insert a
    let entries ← IO.ofExcept (CoreLink.Archive.read (← IO.FS.readBinFile a))
    for (e,i) in entries.zipIdx do out := out.insertIfNew (a,e.name) i
  return out

/-- LLD's order. -/
def lld (units : Array Input) (ranks : Ranks) (wanted : List Name) : Array Nat := Id.run do
  let mut l : Loaded := {needed := Std.HashSet.ofList wanted}
  let fuel := units.size+1
  let mut archives : Std.HashSet String := {}
  for h : i in [:units.size] do
    let some (a,_) := archive? units[i].name | l := load units fuel i l; continue
    if archives.contains a then continue
    archives := archives.insert a
    let members := units.toList.zipIdx.filterMap fun (u,j) => do
      let (b,m) ← archive? u.name
      guard (a == b)
      return ((ranks[(b,m)]?).getD 0,j)
    for (_,j) in members.mergeSort fun s t => s.1 ≤ t.1 do
      for s in ((units[j]?).map (·.object.symbols)).getD #[] do
        if s.isLocal || s.sect == 0 || l.defined.contains s.name || l.offered.contains s.name then continue
        l := {l with offered := l.offered.insert s.name j}
        if l.needed.contains s.name then l := load units fuel j l
  for n in wanted do
    if let some j := l.offered[n]? then l := load units fuel j l
  -- Nothing gets lost, even if this function does not see why it was loaded.
  return l.done ++ (Array.range units.size).filter (!l.seen.contains ·)

end Order

def Linker.order (l : Linker) (units : Array Input) (wanted : List Name) : IO (Array Input) := do
  if l != .lld then return units
  return (Order.lld units (← Order.ranks units) wanted).filterMap (units[·]?)

end SystemLink.Debug
