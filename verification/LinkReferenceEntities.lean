import LinkReferenceSectionBounds

/-! A compiler may put many independent constants or strings in one
mergeable section. Split eligible sections after selection and GC, before
choosing aliases. No archive lookup depends on these extra identities. -/
namespace LinkReference.Entities
open LinkObjects LinkPlan LinkResolve Relr.Elf

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq

def Span.has (s : Span) (offset : Nat) :=
  s.start ≤ offset && offset < s.stop

def Span.length (s : Span) := s.stop - s.start

/-- A zero *code unit* ends a string, including an empty one.
Collect the exclusive ends of the entities in a single scan. -/
def ends (p : Part) : List Nat := Id.run do
  let strings := p.flags &&& 32 != 0
  let mut zero := true
  let mut result := []
  for a in p.block.sites do
    zero := zero && a.addend == 0
    let last := a.offset+1
    if last % p.stride == 0 then
      if !strings || zero then result := last :: result
      zero := true
  return result.reverse

def spans (p : Part) :=
  let stops := ends p
  (0 :: stops).zipWith Span.mk stops

/-- A section symbol's addend selects a byte within the input, also in a
PC-relative field, whose addend includes the distance to the next
instruction. GNU ld, LLD and Bald read it like this, and assemblers keep a
label where it would matter. For a named label the offset is already known
and the addend applies after placement. -/
def offset (a : Site) (d : Defn) : Option Nat := do
  if d.kind != 3 then return d.value
  let i := (d.value : Int) + a.addend
  guard (0 ≤ i)
  return i.toNat

def references (j : Job) :=
  let resolve := (oracleTable j.source.input).find
  (sites j.source resolve).filterMap fun a => do
    if a.kind.isSize then return ← none
    let d ← a.key.bind resolve
    return (d.sectionId,offset a d)

/-- Give each entry its own address only when all uses are understood
and every entry has an address-bearing reference. Keep public objects
and labels spanning multiple entries contiguous. -/
def split (refs : List (Nat × Option Nat)) (p : Part) : List Span := Id.run do
  if !Sharing.eligible p || !p.block.markers.isEmpty ||
      !p.labels.all (fun s => s.binding == 0) then return []
  let xs := spans p
  let used := (refs.filter fun x => x.1 == p.block.id).map Prod.snd
  if xs.length < 2 || xs.length > used.length || !used.all (fun k => k.any (· < p.size)) ||
      !xs.all (fun s => used.any (fun k => k.any s.has)) ||
      !p.labels.all (fun l => xs.any fun s => s.has l.value && l.value+l.size ≤ s.stop) then
    return []
  return xs

structure Entry where
  owner : Nat
  span : Span
  serial : Nat
  deriving DecidableEq

def Entry.id (e : Entry) := if e.span.start == 0 then e.owner else e.serial
def Entry.key (e : Entry) := e.serial * 257
def Entry.defn (e : Entry) : Defn := ⟨e.key,e.id,0,0,0,3,none⟩

def entries (j : Job) : List Entry := Id.run do
  if j.options.script.isSome then return []
  -- Named ranges pin their own members, not unrelated strings.
  let pinned := j.options.hints.map Prod.fst
  let refs := references j
  let cuts := (j.parts.flatMap fun p => (split refs p).map (p.block.id,·)).filter fun c =>
    !pinned.contains c.1
  if cuts.isEmpty then return []
  let os := select j.source.input
  let used := j.absoluteIds ++ discarded j.source.input ++ j.source.blocks.map Block.id ++
    (os.flatMap Object.refs).map Ref.key ++ (os.flatMap Object.defs).map Defn.key
  let start := used.foldl max 0 + 1
  return cuts.indexed.map fun (i,id,s) => ⟨id,s,start+i⟩

def find (es : List Entry) (id n : Nat) :=
  es.find? fun e => e.owner == id && e.span.has n

/-- An address at the end of the section belongs to its last entry. -/
def destination (es : List Entry) (a : Site) (d : Defn) : Option Entry := do
  guard (!a.kind.isSize)
  let n ← offset a d
  (find es d.sectionId n).or (es.find? fun e => e.owner == d.sectionId && e.span.stop == n)

def move (resolve : Resolve) (es : List Entry) (a : Site) : Site := Id.run do
  if let some e := find es a.owner a.offset then
    return { a with owner := e.id, offset := a.offset - e.span.start }
  let some d := a.key.bind resolve | return a
  let some e := destination es a d | return a
  return { a with key := some e.key, addend := (d.value : Int) + a.addend - e.span.start }

def Entry.part (e : Entry) (p : Part) (sites : List Site) : Part :=
  let labels := (p.labels.filter (fun sym => e.span.has sym.value)).map fun sym =>
    {sym with value := sym.value-e.span.start}
  let alignment := Nat.gcd (max 1 p.alignment) e.span.start
  let block := { p.block with id := e.id, sites := (sites.drop e.span.start).take e.span.length }
  { p with block, size := e.span.length, alignment, labels }

def parts (resolve : Resolve) (es : List Entry) (p : Part) :=
  let fields := p.block.sites.map (move resolve es)
  let xs := es.filter (·.owner == p.block.id)
  if xs.isEmpty then [{p with block.sites := fields}]
  else xs.map (fun e => e.part p fields)

/-- Materialize only the already selected files. A synthetic local
section symbol denotes each entry, and GC has already completed. -/
def lower (j : Job) (es : List Entry) : Job :=
  let extra : Object := ⟨[],es.map Entry.defn,[],none,[],[],[],[],{}⟩
  let input : Input := ⟨select j.source.input ++ [extra],[],.lazy⟩
  let ps := j.parts.flatMap (parts (oracle j.source.input) es)
  {j with parts := ps, source := ⟨input,ps.map Part.block,[],false,[]⟩}

end LinkReference.Entities
