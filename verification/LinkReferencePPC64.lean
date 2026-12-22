import LinkReferencePPC64Fields
import LinkReferenceBranchStub

/-! Static PowerPC64 ELFv2. A single TOC serves the executable. Its
origin is 32 KiB past the first GOT word, which stores that origin.
Function pointers continue to denote the global entry. -/
namespace LinkReference.PPC64
open Arch LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

def tocName := LinkReserved.ascii ".TOC."
def tocKey := key tocName
def bias := 32768

def entryOffset (other : Nat) :=
  if other/32 ≤ 1 then 0 else 2^(other/32)

/-- Only a defined function may carry a local-entry encoding. Validate
it against its actual code before masking the ABI bits for the common
visibility reader. The original symbol remains on its input part. -/
def declarations (f : FileInfo) : ResultOf FileInfo := do
  for s in f.symbols do
    if s.name == tocName then
      need (s.sect == 0 && s.binding == 1 && s.kind == 0) "conflicting PowerPC TOC definition"
    if s.other < 4 then continue
    let skip := entryOffset s.other
    need (s.other%32 < 4 && s.other/32 < 7 && s.kind == 2 && !s.name.isEmpty &&
      s.value%4 == 0 && (s.size == 0 || skip+4 ≤ s.size) &&
      f.sections[s.sect]?.any (fun p =>
        p.kind == 1 && p.flags &&& 7 == 6 && s.value+skip+4 ≤ p.size)) "invalid PowerPC local entry"
  return {f with symbols := f.symbols.map fun s => {s with other := s.other%4}}

def needsToc (r : Fixup) := tocRelative r.code || r.code == 51 || r.key == some tocKey

def initial (rs : List Fixup) (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part)
    (absolute : List Absolute) : ResultOf Job := do
  let withToc := rs.filter needsToc
  if withToc.isEmpty then return ← selectParts gc opt .reference i ps absolute
  need ((lookup i tocKey).isNone && ps.all (·.name != LinkReserved.ascii ".got"))
    "conflicting PowerPC TOC"
  let id := LinkIndex.stride * (i.regular.length+1)
  let defn : Defn := ⟨tocKey,id,bias,1,0,0,none⟩
  let owner : Object := ⟨[],[defn],[],none,[],[],[],[],{}⟩
  let input := {i with regular := i.regular ++ [owner]}
  let header : Site := ⟨id,0,.abs64,some tocKey,0,false⟩
  let block : Block := ⟨owner,id,[header],false,false,[],none⟩
  let label : Objects.Symbol := ⟨tocName,0,0,0,bias,0⟩
  let got : Part := ⟨block,8,3,false,LinkReserved.ascii ".got",8,[label],8,[],false,none⟩
  -- A TOC16 row may only name the data object. Record the implicit
  -- dependency too, so the table follows its last user through GC.
  let parts := ps.map fun p =>
    if !withToc.any (fun r => r.owner == p.block.id) then p
    else {p with block.markers := ⟨tocKey,false⟩ :: p.block.markers}
  -- Small-model DS loads only reach the 64 KiB window starting at
  -- .got. Collect input .toc words here before unrelated writable data.
  let (tables,other) := parts.partition (·.name == LinkReserved.ascii ".toc")
  selectParts gc opt .reference input (got :: (tables ++ other)) absolute

def width : Nat → ResultOf Nat
  | 1 | 10 | 11 | 26 | 50 | 64 | 116 | 124 => pure 4
  | 3 | 4 | 5 | 6 | 39 | 40 | 41 | 42 | 47 | 48 | 49
  | 56 | 57 | 63 | 249 | 250 | 251 | 252 => pure 2
  | 38 | 44 | 51 | 132 => pure 8
  | _ => throw "unsupported PowerPC64 relocation"

def other (j : Job) (d : Defn) : ResultOf Nat := do
  if d.kind != 2 then return 0
  let some p := j.parts.find? (·.block.id == d.sectionId) | return 0
  let matching := p.labels.filter fun s =>
    s.kind == d.kind && s.value == d.value && s.binding == d.binding &&
      (s.binding == 0 || key s.name == d.key)
  let values := (matching.map (·.other)).eraseDups
  need (values.length ≤ 1) "ambiguous PowerPC local entry"
  return values.headD 0

def skip (j : Job) (r : Fixup) : ResultOf Nat := do
  let some d := r.winner j | return 0
  let flags ← other j d
  let offset := entryOffset flags
  need (if noToc r.code then offset == 0 else flags/32 != 1)
    "PowerPC call requires a TOC interworking stub"
  return offset

def toc (j : Job) (l : Layout) : ResultOf Nat := do
  let some d := lookup j.source.input tocKey | throw "missing PowerPC TOC"
  return target l d

def encode (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  let pc := r.place j l
  let dest := r.destination j l
  let put := word r.owner r.offset
  if control r.code then
    need (pc%4 == 0) "unaligned PowerPC branch site"
    let delta := dest + ↑(← skip j r) - pc
    return [put (← branch r.code r.original delta)]
  if r.code == 132 then
    let (a,b) ← prefixed pc r.original (dest - pc)
    return [put a, word r.owner (r.offset+4) b]
  if r.code ≥ BranchStub.localCode then
    need (pc%4 == 0) "unaligned PowerPC stub caller"
    return [put (← branch (r.code-BranchStub.localCode) r.original (r.addend-r.offset))]
  if r.code == BranchStub.body || r.code == BranchStub.save then
    return ← BranchStub.emit r dest true
  if r.code == 1 then
    need (decide (-2147483648 ≤ dest ∧ dest < 4294967296)) "PowerPC word overflow"
    return [put (dest % 4294967296).toNat]
  if r.code == 26 then return ← r.relative32 j l
  if r.code == 38 then return [r.field .abs64]
  if r.code == 44 then return [r.field .pc64]
  if r.code == 51 then
    need (r.key.isNone || r.key == some tocKey) "invalid PowerPC TOC operand"
    return [⟨r.owner,r.offset,.abs64,some tocKey,r.addend,false⟩]
  let value ← if tocRelative r.code then do pure (dest - ↑(← toc j l))
    else pure (if relative r.code then dest - pc else dest)
  let field ← immediate r.code r.original value
  if r.width == 4 then
    let op := r.original/67108864
    need (pc%4 == 0 && ((r.code == 50 && op == 15) ||
      (r.code == 64 && (op == 58 || op == 62)) || (r.code == 48 && op == 14)))
      "unexpected PowerPC TOC instruction"
    return [put (r.original/65536*65536 + field)]
  return half r.owner r.offset field

def relocate (j : Job) (rs : List Fixup) : ResultOf Job :=
  materialize j rs (encode j ·)

def backend : Backend where
  machine := 21
  flags := 2
  acceptsFlags := fun f => f == 0 || f == 2
  declarations := declarations
  initial := initial
  selectRows := fun _ rs _ => pure (rs.map fun r =>
    if r.code == 51 && r.key.isNone then {r with operand := some ⟨tocKey,false⟩} else r)
  width := width
  relocate := relocate

end LinkReference.PPC64
