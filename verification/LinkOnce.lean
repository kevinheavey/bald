import LinkResolve
import LinkFirst
import LinkBuckets
import LinkReserved
import RelrObjects

/-! GNU linkonce sections predate SHT_GROUP. Exact section names
compete separately from COMDAT signatures. A matching single-member
group can also represent the same definition. -/
namespace LinkResolve.LinkOnce
open Relr.Elf Relr.Elf.Objects LinkReserved

private def root := ascii ".gnu.linkonce."

def suffix (name : List Nat) :=
  ((name.drop root.length).dropWhile (· != '.'.toNat)).drop 1

def ordinary (name : List Nat) (flags kind : Nat) : Bool :=
  let family := fun tag => (root ++ ascii tag).isPrefixOf name
  root.isPrefixOf name && !(suffix name).isEmpty &&
    match flags &&& 7, kind with
    | 6, 1 => family "t." || family "lt."
    | 2, 1 => family "r." || family "lr."
    | 3, 1 => family "d." || family "s." || family "l."
    | 3, 8 => family "b." || family "sb." || family "lb."
    | _, _ => false

abbrev Row := List Nat × Section

def record (b : ByteArray) (strings : Section) (s : Section) : Option Row :=
  if s.index > 0 && s.flags &&& 0x202 == 2 && (s.kind == 1 || s.kind == 8) then
    match nameAt b strings (number b (number b 40 8 + 64*s.index) 4) with
    | .ok name => if ordinary name s.flags s.kind then some (name,s) else none
    | .error _ => none
  else none

def rows (b : ByteArray) (f : FileInfo) (strings : Section) :=
  f.sections.toList.filterMap (record b strings)

private def symbols (t : LinkBuckets.Table Symbol) (n : Nat) :=
  (LinkBuckets.get t n).filterMap fun s =>
    if s.kind == 3 then none else some (s.name,s.info,s.other)

/-- A read-only table loses with the copy of the function it refers
to. Preserve its own name as an independent deduplication key. -/
def companions (names : LinkFirst.Index (List Nat) Row) (name : List Nat) :=
  if (ascii ".gnu.linkonce.t.").isPrefixOf name then
    (names.find (ascii ".gnu.linkonce.r." ++ suffix name)).toList
  else []

def entry (key : List Nat → Nat) (file : Nat) (t : LinkBuckets.Table Symbol)
    (names : LinkFirst.Index (List Nat) Row) (r : Row) : LinkOnceEntry :=
  let ids := (r :: companions names r.1).map (fun m => m.2.index + LinkIndex.stride * file)
  -- A real ELF signature cannot start with a NUL byte.
  ⟨key (0 :: r.1),ids,⟨key (suffix r.1),r.2.kind,symbols t r.2.index⟩⟩

def single (f : FileInfo) (t : LinkBuckets.Table Symbol) (g : Group) : Option LinkOnceShape := do
  let [id] := g.sections | none
  let s ← f.sections[id % LinkIndex.stride]?
  return ⟨g.signature,s.kind,symbols t s.index⟩

def read (key : List Nat → Nat) (file : Nat) (b : ByteArray) (f : FileInfo)
    (strings : Section) (gs : List Group) : LinkOnce :=
  if number b 18 2 != 62 then {} else
  let rs := rows b f strings
  if rs.isEmpty && gs.isEmpty then {} else
  let t := LinkBuckets.build Symbol.sect f.symbols.toList
  let names := LinkFirst.build Prod.fst rs
  ⟨rs.map (entry key file t names),gs.filterMap (single f t)⟩

end LinkResolve.LinkOnce
