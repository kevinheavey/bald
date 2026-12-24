import LinkCrel
import LinkZlib
import LinkStaticBytes
import LinkMoved

/-! Expand selected x86-64 relocation inputs before choosing the GOT
or runtime reader. Only table headers and appended RELA rows change.
The rest of the linker still checks the original target and symbols. -/
namespace LinkReference.StaticRelocations
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

def encoded (s : Section) := s.kind == crelKind || s.kind == 9

def width (code : Nat) : ResultOf Nat := do
  -- NONE and TLSDESC_CALL mark an instruction without a field.
  if code == 0 || code == 35 then return 0
  if code == 17 || code == 18 then return 8
  if [19,20,21,23,34,45].contains code then return 4
  if let some k := gotKind code then return k.form.width
  return (← kindOf code).form.width

/-- The field holds a two's-complement addend, not an address. Read
it from the unchanged object and sign-extend it to the ELF64 word. -/
def implicitWord (b : ByteArray) (s : Section) (r : Record) : ResultOf Nat := do
  let n ← width r.code
  need (r.offset+n ≤ s.size && s.start+r.offset+n ≤ b.size) "out-of-range implicit addend"
  if n == 0 then return 0
  let x := number b (s.start+r.offset) n
  return if x < 2^(8*n-1) then x else 2^64 - 2^(8*n) + x

/-- The file and section to read implicit addends from. Those of a compressed section are in its expanded contents. -/
def opened (b : ByteArray) (s : Section) : ResultOf (ByteArray × Section) := do
  if s.flags &&& 0x800 == 0 then return (b,s)
  let data := b.extract s.start (s.start+s.size)
  need (data.size ≥ 24 && number data 0 4 == 1) "implicit addends in a section with an unknown compression"
  let out ← LinkZlib.inflate (data.extract 24 data.size) (number data 8 8)
  return (out,{s with start := 0, size := out.size})

def decodeTable (b : ByteArray) (t : Section) : ResultOf LinkCrel.Table := do
  if t.kind == crelKind then
    need (t.stride == 0 || t.stride == 1) "invalid CREL entry size"
    return ← decode (b.extract t.start (t.start+t.size))
  need (t.kind == 9 && t.stride == 16 && t.size % 16 == 0) "invalid REL entry size"
  return ⟨false,(List.range (t.size/16)).map fun i =>
    let p := t.start + 16*i
    ⟨number b p 8,number b (p+12) 4,number b (p+8) 4,0⟩⟩

def records (b : ByteArray) (f : FileInfo) (t : Section) : ResultOf (List Record) := do
  let some s := f.sections[t.info]? | throw "missing relocation target"
  need (t.info != 0 && !s.relocations && t.flags &&& 2 == 0 && t.link == f.table &&
    f.table != 0 && t.start+t.size ≤ b.size) "invalid relocation table"
  let table ← decodeTable b t
  need (table.rows.isEmpty || s.kind != 8) "relocation applied to NOBITS"
  let (held,s) ← if table.hasAddends || table.rows.isEmpty then pure (b,s) else opened b s
  table.rows.mapM fun r => do
    need (r.symbol < f.symbols.size) "bad relocation symbol index"
    if table.hasAddends then return r
    return {r with addend := ← implicitWord held s r}

private def append (b : ByteArray) (n value : Nat) : ByteArray := Id.run do
  let mut out := b
  for i in [:n] do out := out.push (value >>> (8*i)).toUInt8
  return out

def write (sh : Nat) (out : ByteArray) (t : Section) (rs : List Record) : ByteArray := Id.run do
  let p := sh + 64*t.index
  let start := (out.size+7)/8*8
  let mut data := append out (start-out.size) 0
  data := StaticBytes.put data (p+4) 4 4
  data := StaticBytes.put data (p+24) 8 start
  data := StaticBytes.put data (p+32) 8 (rs.length*24)
  data := StaticBytes.put data (p+48) 8 8
  data := StaticBytes.put data (p+56) 8 24
  for r in rs do
    data := append data 8 r.offset
    data := append data 4 r.code
    data := append data 4 r.symbol
    data := append data 8 r.addend
  return data

def row (b : ByteArray) (p : Nat) : Record :=
  ⟨number b p 8,number b (p+12) 4,number b (p+8) 4,number b (p+16) 8⟩

def matchesTable (out : ByteArray) (g : FileInfo) (t : Section) (rs : List Record) : Bool :=
  g.sections[t.index]?.any fun u =>
    u.kind == 4 && u.link == t.link && u.info == t.info && u.flags == t.flags &&
    u.stride == 24 && u.size == rs.length*24 && u.start+u.size ≤ out.size &&
    rs.zipIdx.all fun (r,i) => row out (u.start + 24*i) == r

/-- Every section keeps its flags, and every relocation table its section and the symbols that it uses. -/
def sameUses (b out : ByteArray) (f g : FileInfo) : Bool :=
  g.sections.size == f.sections.size && (f.sections.toList.zip g.sections.toList).all fun (q,t) =>
    t.flags == q.flags && t.relocations == q.relocations &&
      (!q.relocations || (t.info == q.info && Edited.symbolsOf out t == Edited.symbolsOf b q))

def expand (b : ByteArray) (f : FileInfo) : ResultOf (ByteArray × FileInfo) := do
  let tables := f.sections.toList.filter encoded
  if tables.isEmpty then return (b,f)
  need (StaticBytes.directory b f) "relocation directory overlaps section data"
  let decoded ← tables.mapM fun t => do return (t,← records b f t)
  let out := decoded.foldl (fun acc (t,rs) => write (number b 40 8) acc t rs) b
  let g ← readInfoAs 8 1 out
  need (g.table == f.table && g.sections.size == f.sections.size &&
    decoded.all fun (t,rs) => matchesTable out g t rs) "changed expanded relocation"
  need (Edited.moved b out) "expanding relocations changed another section"
  need (sameUses b out f g) "expanding relocations changed a symbol number"
  return (out,g)

end LinkReference.StaticRelocations
