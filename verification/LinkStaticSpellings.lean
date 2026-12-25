import LinkStaticBinding
import LinkStaticBytes
import LinkMovedRows

/-! Lower a selected file to ordinary static inputs. Preserve every
symbol index, relocation, section body and local name. An extra copy
of the original string table keeps section names and shared suffixes
intact, including when Clang uses it as the section name table. -/
namespace LinkReference.StaticVersion
open LinkObjects Relr.Elf Relr.Elf.Objects

def spelling (vs : List Alias) (s : Symbol) :=
  if s.binding == 0 then s.name else canonical vs s.name

def sameRow (vs : List Alias) (x y : Symbol) :=
  y.name == spelling vs x && y.sect == x.sect && y.info == x.info &&
    y.other == x.other && y.value == x.value && y.size == x.size

theorem row_spelling {vs x y} (ok : sameRow vs x y) :
    y = {x with name := spelling vs x} ∧
    (y.name = x.name ∨ x.binding ≠ 0 ∧ ∃ v ∈ vs, x.name = v.name ∧
      y.name = v.target.full) := by
  simp only [sameRow,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨name,sect⟩,info⟩,other⟩,value⟩,size⟩ := ok
  refine ⟨?_,?_⟩
  · cases y
    simp_all
  rw [name,spelling]
  split
  · exact .inl rfl
  · rename_i global
    by_cases eq : canonical vs x.name = x.name
    · exact .inl eq
    · exact .inr ⟨by simpa using global,canonical_source eq⟩

/-- Only the symbol name offsets and the location and length of the
string table may change. Reject aliases between those metadata ranges
and any other input data before writing the private copy. -/
def separated (b : ByteArray) (f : FileInfo) (t : Section) : Bool :=
  StaticBytes.directory b f && t.start ≥ 64 &&
    f.sections.all fun s => s.kind == 0 || s.kind == 8 || s.size == 0 ||
      s.index == t.index || s.start+s.size ≤ t.start || t.start+t.size ≤ s.start

private def extend (vs : List Alias) (b : ByteArray) (f : FileInfo) : ResultOf ByteArray := do
  let some t := f.sections[f.table]? | throw "missing versioned symbol table"
  let some str := f.sections[t.link]? | throw "missing versioned strings"
  need (separated b f t && t.kind == 2 && t.stride == 24 && t.size == 24*f.symbols.size &&
    t.start+t.size ≤ b.size && str.start+str.size ≤ b.size) "overlapping versioned metadata"
  let mut out := b
  let mut names := b.extract str.start (str.start+str.size)
  for (s,i) in f.symbols.toList.zipIdx do
    let n := spelling vs s
    if n == s.name then continue
    need (names.size < 2^32) "oversized symbol spelling table"
    out := StaticBytes.put out (t.start+24*i) 4 names.size
    for x in n do names := names.push x.toUInt8
    names := names.push 0
  let pos := number b 40 8 + 64*str.index
  out := StaticBytes.put (StaticBytes.put out (pos+24) 8 b.size) (pos+32) 8 names.size
  return out ++ names

def payload (s : Section) (b : ByteArray) := b.extract s.start (s.start+s.size)

def unchanged (f : FileInfo) (b result : ByteArray) (s : Section) :=
  s.index == f.table || s.kind == 0 || s.kind == 8 || payload s b == payload s result

def rewrite (vs : List Alias) (b : ByteArray) (f : FileInfo) : ResultOf ByteArray := do
  if f.symbols.toList.all (fun s => spelling vs s == s.name) then return b
  let result ← extend vs b f
  let actual ← readInfoAs 8 1 result
  need (actual.table == f.table && actual.symbols.size == f.symbols.size &&
    (f.symbols.toList.zip actual.symbols.toList).all (fun (x,y) => sameRow vs x y) &&
    f.sections.toList.all (unchanged f b result)) "changed versioned symbol metadata"
  need (Edited.moved b result) "changing a versioned name changed a section"
  need (Edited.sameRows (Edited.placeIn (Edited.numbers f actual)) (Edited.symbolIn f actual) b result f actual &&
    f.sections.toList.all fun s => !s.relocations || (actual.sections[s.index]?).any fun t => t.kind == s.kind && t.info == s.info && t.stride == s.stride &&
      Edited.placeIn (Edited.numbers f actual) s.info == s.info)
    "changing a versioned name changed relocations"
  return result

end LinkReference.StaticVersion
