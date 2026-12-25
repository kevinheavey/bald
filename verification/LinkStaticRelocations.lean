import LinkMovedRows

/-! Expand selected x86-64 relocation inputs before choosing the GOT
or runtime reader. Only table headers and appended RELA rows change.
The rest of the linker still checks the original target and symbols. -/
namespace LinkReference.StaticRelocations
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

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
  need (Edited.sameRows (Edited.placeIn (Edited.numbers f g)) (Edited.symbolIn f g) b out f g && Edited.sameNames (Edited.symbolIn f g) f g)
    "expanding relocations changed another one"
  return (out,g)

end LinkReference.StaticRelocations
