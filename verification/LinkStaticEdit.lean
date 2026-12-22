import LinkStaticBytes
import LinkReferenceOrigin

/-! Private edits to a selected x86-64 object. Section numbers, section
contents and existing symbol indices keep their positions, so relocations
and groups that an edit does not name are unaffected. A rewritten symbol
table and its names go after the original bytes. -/
namespace LinkReference.StaticEdit
open LinkObjects Relr.Elf Relr.Elf.Objects

/-- Replace the RELA row at a file offset. -/
structure Row where
  pos : Nat
  offset : Nat
  code : Nat
  symbol : Nat
  addend : Nat
  deriving DecidableEq, Repr

def readRow (b : ByteArray) (pos : Nat) : Row :=
  ⟨pos,number b pos 8,number b (pos+8) 4,number b (pos+12) 4,number b (pos+16) 8⟩

structure Edit where
  /-- Existing symbols by index. A new name replaces the old spelling. -/
  symbols : List (Nat × Symbol) := []
  /-- External symbols, numbered from the end of the original table. -/
  added : List Symbol := []
  rows : List Row := []
  /-- Section bytes by file offset. -/
  bytes : List (Nat × Nat) := []

def Edit.isEmpty (e : Edit) :=
  e.symbols.isEmpty && e.added.isEmpty && e.rows.isEmpty && e.bytes.isEmpty

def sameSymbol (x y : Symbol) :=
  x.name == y.name && x.sect == y.sect && x.info == y.info && x.other == y.other &&
    x.value == y.value && x.size == y.size

def push (b : ByteArray) (n value : Nat) : ByteArray := Id.run do
  let mut out := b
  for i in [:n] do out := out.push (value >>> (8*i)).toUInt8
  return out

def pad (b : ByteArray) : ByteArray := push b ((8 - b.size % 8) % 8) 0

private def tables (b : ByteArray) (f : FileInfo) (e : Edit) : ResultOf ByteArray := do
  if e.symbols.isEmpty && e.added.isEmpty then return b
  let some t := f.sections[f.table]? | throw "missing symbol table"
  let some str := f.sections[t.link]? | throw "missing symbol names"
  need (t.kind == 2 && t.stride == 24 && t.size == 24*f.symbols.size && t.start+t.size ≤ b.size &&
    str.start+str.size ≤ b.size) "invalid symbol table"
  -- An SHT_SYMTAB_SHNDX table would need a new word for each symbol.
  need (e.added.isEmpty || !f.sections.any fun s => s.kind == 18 && s.link == f.table)
    "cannot extend a symbol table with extended section indices"
  need ((e.symbols.map Prod.snd ++ e.added).all fun s => s.sect < 0xff00)
    "cannot edit a symbol with an extended section index"
  let start := (b.size+7)/8*8
  let mut out := pad b ++ b.extract t.start (t.start+t.size)
  let mut names := b.extract str.start (str.start+str.size)
  for (i,s) in e.symbols do
    let p := start+24*i
    if f.symbols[i]?.all (fun old => old.name != s.name) then
      out := StaticBytes.put out p 4 names.size
      for x in s.name do names := names.push x.toUInt8
      names := names.push 0
    out := StaticBytes.put out (p+4) 1 s.info
    out := StaticBytes.put out (p+5) 1 s.other
    out := StaticBytes.put out (p+6) 2 s.sect
    out := StaticBytes.put out (p+8) 8 s.value
    out := StaticBytes.put out (p+16) 8 s.size
  for s in e.added do
    out := push out 4 names.size
    for x in s.name do names := names.push x.toUInt8
    names := names.push 0
    out := push (push (push (push (push out 1 s.info) 1 s.other) 2 s.sect) 8 s.value) 8 s.size
  let sh := number b 40 8
  let tab := sh + 64*t.index
  let strings := sh + 64*str.index
  out := StaticBytes.put out (tab+24) 8 start
  out := StaticBytes.put out (tab+32) 8 (out.size-start)
  out := StaticBytes.put out (strings+24) 8 out.size
  out := StaticBytes.put out (strings+32) 8 names.size
  need (names.size < 2^32) "oversized symbol names"
  return out ++ names

def expected (f : FileInfo) (e : Edit) : List Symbol :=
  (f.symbols.toList.zipIdx.map fun (s,i) => (e.symbols.lookup i).getD s) ++ e.added

/-- The original with the edited ranges of the result. Comparing whole
sections with it covers every byte outside those ranges. -/
def blend (b out : ByteArray) (holes : List (Nat × Nat)) : ByteArray :=
  holes.foldl (fun acc (p,n) => StaticBytes.put acc p n (number out p n)) b

/-- Read the result back. Apart from the listed edits it must hold the
same sections, contents and symbols as the original. -/
def matched (b : ByteArray) (f : FileInfo) (e : Edit) (out : ByteArray) (g : FileInfo) : Bool :=
  let want := expected f e
  let same := blend b out (e.rows.map (fun r => (r.pos,24)) ++ e.bytes.map (fun (p,_) => (p,1)))
  let moved := e.symbols.length + e.added.length > 0
  let strings := ((f.sections[f.table]?).map (·.link)).getD 0
  g.table == f.table && g.symbols.size == want.length &&
    (want.zip g.symbols.toList).all (fun (x,y) => sameSymbol x y) &&
    g.sections.size == f.sections.size &&
    (f.sections.toList.zip g.sections.toList).all (fun (s,u) =>
      u.kind == s.kind && u.flags == s.flags && u.link == s.link && u.info == s.info && u.stride == s.stride &&
      (moved && s.index == f.table || (moved && s.index == strings && s.size ≤ u.size &&
          out.extract u.start (u.start+s.size) == b.extract s.start (s.start+s.size)) ||
        u.start == s.start && u.size == s.size && (s.kind == 0 || s.kind == 8 || 
          same.extract s.start (s.start+s.size) == out.extract s.start (s.start+s.size)))) &&
    e.rows.all (fun r => readRow out r.pos == r) && e.bytes.all (fun (p,v) => Relr.Elf.bytes out p == v)

private def edited (b : ByteArray) (f : FileInfo) (e : Edit) : ResultOf ByteArray := do
  need (StaticBytes.directory b f) "section directory overlaps section data"
  let mut out ← tables b f e
  for r in e.rows do
    out := StaticBytes.put out r.pos 8 r.offset
    out := StaticBytes.put out (r.pos+8) 4 r.code
    out := StaticBytes.put out (r.pos+12) 4 r.symbol
    out := StaticBytes.put out (r.pos+16) 8 r.addend
  for (p,v) in e.bytes do out := StaticBytes.put out p 1 v
  return out

def apply (b : ByteArray) (f : FileInfo) (e : Edit) : ResultOf ByteArray := do
  if e.isEmpty then return b
  let out ← edited b f e
  let g ← readInfoAs 8 1 out
  need (matched b f e out g) "changed private object"
  return out

theorem apply_matched {b out : ByteArray} {f : FileInfo} {e : Edit} (ok : apply b f e = .ok out) :
    (e.isEmpty = true ∧ out = b) ∨
      ∃ g, readInfoAs 8 1 out = .ok g ∧ matched b f e out g = true := by
  unfold apply at ok
  split at ok
  · rename_i empty
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    exact .inl ⟨empty,ok.symm⟩
  obtain ⟨x,_,ok⟩ := bind_read ok
  obtain ⟨g,read,ok⟩ := bind_read ok
  obtain ⟨_,same,ok⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at ok
  subst ok
  exact .inr ⟨g,read,checked same⟩

end LinkReference.StaticEdit
