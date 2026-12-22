import LinkReferenceRuntimeImage

/-! Static ELF64 global offset tables. Number the slots in order of
first live use and emit an ordinary checked absolute pointer per key.
A fully static table can live in a read-only load. -/
namespace LinkReference.Arch.Got
open LinkObjects LinkPlan LinkResolve Relr.Elf

/-- Input section zero cannot be an allocated contribution. Absolute
and COMMON definitions use different reserved section indices. -/
def owner (j : Job) := LinkIndex.stride * j.source.input.regular.length

def slot (id i key : Nat) (weak : Bool) : Site :=
  ⟨id,8*i,.abs64,some key,0,weak⟩

def anchorName := LinkReserved.ascii "_GLOBAL_OFFSET_TABLE_"

def anchored (i : Input) :=
  (lookup i (key anchorName)).any (·.sectionId == LinkIndex.stride * i.regular.length)

/-- Supply the table base in the resolver before looking up archive
members. No synthetic object is needed for an explicit definition. -/
def supply (i : Input) : Input := Id.run do
  let k := key anchorName
  if !(i.regular ++ i.archive).any (fun o => o.refs.any (·.key == k)) ||
      (lookup {i with archive := []} k).isSome then return i
  let d : Defn := ⟨k,LinkIndex.stride * (i.regular.length+1),0,1,0,1,none⟩
  return {i with regular := i.regular ++ [⟨[],[d],[],none,[],[],[],[],{}⟩]}

/-- With an explicit reference to the base, reserve the initial
zero word used by GNU static links. A table with no symbol slots
can still supply the origin for a table-relative displacement. -/
def makePart (opt : LinkOptions) (i : Input) (keys : List Nat) (pad retain : Bool) : Part :=
  let id := LinkIndex.stride * i.regular.length
  let extra := pad || keys.isEmpty
  let header : List Site := if extra then [⟨id,0,.abs64,none,0,false⟩] else []
  let entries := keys.indexed.map fun (n,k) =>
    slot id (n+extra.toNat) k (lookup i k).isNone
  let block : Block := ⟨opt.command,id,header ++ entries,retain,false,[],none⟩
  let labels := if anchored i then [⟨anchorName,0,1,0,0,0⟩] else []
  ⟨block,(keys.length+extra.toNat)*8,2,false,LinkReserved.ascii ".got",8,labels,8,[],false,none⟩

def part (j : Job) (keys : List Nat) (pad : Bool := anchored j.source.input) :=
  makePart j.options j.source.input keys pad true

/-- An ordinary reference to the anchor participates in section GC.
The initial word is replaced with the live table after selection. -/
def initial (gc : Bool) (opt : LinkOptions) (i : Input) (parts : List Part)
    (absolute : List Absolute) : ResultOf Job := do
  let input := supply i
  let init := if anchored input then [makePart opt input [] true false] else []
  selectParts gc opt .reference input (parts ++ init) absolute

def named (j : Job) : Bool :=
  anchored j.source.input && j.parts.any (·.block.id == owner j)

def rebuild (j : Job) (uses : List Nat) (base : Bool) : ResultOf Job := do
  let keep := base || named j || !uses.isEmpty
  let parts := j.parts.filter (·.block.id != owner j)
  let got := part j uses.eraseDups
  need (!keep || parts.all (·.name != got.name)) "conflicting static GOT"
  let next := if keep then parts ++ [got] else parts
  selectParts j.source.gc j.options .reference j.source.input next j.absolute

def reserve (j : Job) (uses : List Nat) (base : Bool) : ResultOf Job :=
  if uses.isEmpty && !base && !named j then pure j else rebuild j uses base

def matchesKey (j : Job) (k : Nat) (s : Site) :=
  s.owner == owner j && s.key == some k && decide (s.kind = .abs64) &&
    s.addend == 0 && s.offset % 8 == 0

def address (j : Job) (k : Nat) (l : Layout := layout j) : ResultOf Nat := do
  let fields := sites j.source (oracle j.source.input)
  let some s := fields.find? (matchesKey j k) | throw "missing static GOT entry"
  return (atId l (owner j)).address + s.offset

end LinkReference.Arch.Got
