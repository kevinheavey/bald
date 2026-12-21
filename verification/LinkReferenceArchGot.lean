import LinkReferenceRuntimeImage

/-! Static ELF64 global offset tables. Number the slots in order of
first live use and emit an ordinary checked absolute pointer per key.
A fully static table can live in a read-only load. -/
namespace LinkReference.Arch.Got
open LinkObjects LinkPlan LinkResolve Relr.Elf

/-- Input section zero cannot be an allocated contribution. Absolute
and COMMON definitions use different reserved section indices. -/
def owner (j : Job) := j.source.input.regular.length * 65536

def slot (id i key : Nat) (weak : Bool) : Site :=
  ⟨id,8*i,.abs64,some key,0,weak⟩

def part (j : Job) (keys : List Nat) : Part :=
  let entries := keys.indexed.map fun (i,k) =>
    slot (owner j) i k (lookup j.source.input k).isNone
  let block : Block := ⟨j.options.command,owner j,entries,true,false,[]⟩
  ⟨block,keys.length*8,2,false,".got".toList.map Char.toNat,8,[],8⟩

def reserve (j : Job) (uses : List Nat) : ResultOf Job := do
  if uses.isEmpty then return j
  let got := part j uses.eraseDups
  need (j.parts.all fun p => p.block.id != got.block.id && p.name != got.name)
    "conflicting static GOT"
  selectParts j.source.gc j.options .reference j.source.input (j.parts ++ [got]) j.absolute

def matchesKey (j : Job) (k : Nat) (s : Site) :=
  s.owner == owner j && s.key == some k && decide (s.kind = .abs64) &&
    s.addend == 0 && s.offset % 8 == 0

def address (j : Job) (k : Nat) (l : Layout := layout j) : ResultOf Nat := do
  let fields := sites j.source (oracle j.source.input)
  let some s := fields.find? (matchesKey j k) | throw "missing static GOT entry"
  return (atId l (owner j)).address + s.offset

end LinkReference.Arch.Got
