import LinkReferenceDynamicExceptionInput
import LinkReferenceDynamicVtables

/-! C++ inline functions and Clang's termination helper can own their
own COMDAT groups. A grouped LSDA and the FDE selecting it must have
exactly the same lifetime as the code. -/
namespace LinkReference.Dynamic.Exceptions.CodeGroups
open LinkObjects Relr.Elf Relr.Elf.Objects LinkResolve

def inFile (i : Nat) (g : Group) : Group :=
  ⟨g.signature,g.sections.map (· + LinkIndex.stride * i)⟩

private def members (f : FileInfo) (s : Section) : ResultOf (List Nat) := do
  let rels := tablesFor f s
  need (rels.length ≤ 1 && rels.all fun r => r.flags == 0x200 || r.flags == 0x240)
    "invalid inline relocation group"
  return s.index :: rels.map Section.index

private def weakCode (s : Section) (defs : List Objects.Symbol) :=
  s.kind == 1 && s.flags == 0x206 && s.size > 0 && !defs.isEmpty &&
    defs.all (fun d => d.info == 0x22 && d.value == 0 && d.size == s.size &&
      (d.other == 0 || d.other == 2))

/-- GCC puts the deleting destructor in a second text section of
the same D5 group as the aliased complete and base destructors.
Require all three names to belong to that exact group signature. -/
def destructorPair (signature : Name) (aliases deleting : List Name) : Bool :=
  let stem := signature.take (signature.length-4)
  let base := stem ++ ascii "D2Ev"
  let whole := stem ++ ascii "D1Ev"
  (ascii "_ZN").isPrefixOf stem &&
    (Rtti.Mangled.full .name {rest := stem.drop 2 ++ ascii "E"}).isSome &&
    signature == stem ++ ascii "D5Ev" &&
    (aliases == [base,whole] || aliases == [whole,base]) &&
    deleting == [stem ++ ascii "D0Ev"]

/-- Accept the compiler shape with a single weak function (possibly
with aliases), its relocations, and an optional exception table with
its own relocations. GCC can use a local group signature for a set of
constructor or destructor variants. -/
def read (b : ByteArray) (f : FileInfo) (md : Metadata) (i : Nat)
    (ts : List Vtables.Table) : ResultOf (List Group) := do
  need (decide (md.object.groups.flatMap Group.sections).Nodup &&
    decide (md.object.groups.map Group.signature).Nodup) "overlapping or duplicate runtime groups"
  let mut groups := []
  for h in f.sections do
    if h.kind != 17 then continue
    let g ← readGroup 0 b f h
    let some id := g.sections.head? | throw "empty runtime group"
    let some s := f.sections[id]? | throw "missing group member"
    let some signature := f.symbols[h.info]? | throw "invalid code group signature"
    if Vtables.signature signature.name then
      Vtables.group f ts signature.name g
      groups := inFile i g :: groups
      continue
    if s.flags &&& 4 == 0 then continue
    let defs := f.symbols.toList.filter fun d => d.sect == s.index && d.binding != 0
    need (weakCode s defs &&
      (signature.sect == s.index && signature.binding == 2 ||
        signature.sect == h.index && signature.info == 0 && signature.value == 0 && signature.size == 0))
      "invalid inline function group"
    let ids ← members f s
    let rest := g.sections.drop ids.length
    let tail ← if let some t := rest.head? then do
      let some table := f.sections[t]? | throw "missing inline group member"
      if table.flags &&& 4 != 0 then
        let extra := f.symbols.toList.filter fun d => d.sect == t && d.binding != 0
        need (signature.sect == h.index && weakCode table extra &&
          destructorPair signature.name (defs.map (·.name)) (extra.map (·.name)))
          "invalid deleting destructor group"
        members f table
      else
        let name ← nameAt b md.strings (number b (number b 40 8+64*t) 4)
        need (table.kind == 1 && table.flags == 0x202 && table.size > 0 && isExceptionTable name &&
          f.symbols.all fun d => d.sect != t || d.binding == 0) "invalid grouped exception table"
        members f table
    else pure []
    need (g.sections == ids ++ tail) "invalid inline group membership"
    groups := inFile i g :: groups
  return groups.reverse

def connected (groups : List Group) (r : Record) :=
  groups.all fun g => g.sections.contains r.frame.code == g.sections.contains r.table

def frames (lost : List Nat) (rs : List Frames.Record) := rs.filter fun r => !lost.contains r.code

def exceptional (lost : List Nat) (rs : List Record) := rs.filter fun r => !lost.contains r.frame.code

end LinkReference.Dynamic.Exceptions.CodeGroups
