import LinkReferenceDynamicInput

/-! Construct both lookup tables from the same ordered dynamic symbols.
One bucket suffices for the small reference images. The GNU bloom filter
and fingerprints still depend on every exported name. -/
namespace LinkReference.Dynamic
open Relr.Elf
open Relr.Dynamic.HashIndex (gnuHash)

def words (w : Nat) (xs : List Nat) : List Cell :=
  xs.indexed.map fun (i,x) => ⟨w*i,w,x⟩

private def sysv (count : Nat) : Chunk :=
  let chain := (List.range count).map fun i => if i+1 == count then 0 else i+2
  ⟨".hash",5,2,4,4,".dynsym",0,words 4 ([1,count+1,if count == 0 then 0 else 1,0] ++ chain)⟩

private def gnu (first : Nat) (names : List Name) : Chunk :=
  let hashes := names.map gnuHash
  let bits := hashes.foldl (fun b h => b ||| (1 <<< (h%64)) ||| (1 <<< ((h >>> 6)%64))) 0
  let chains := hashes.indexed.map fun (i,h) =>
    2*(h/2) + if i+1 == hashes.length then 1 else 0
  let bucket := if hashes.isEmpty then 0 else first
  ⟨".gnu.hash",0x6ffffff6,2,8,0,".dynsym",0,
    words 4 [1,first,1,6] ++ [⟨16,8,bits⟩,⟨24,4,bucket⟩] ++
    (words 4 chains).map fun c => {c with pos := c.pos+28}⟩

def definition (j : Job) (m : Map) (s : Objects.Symbol) : Symbol :=
  let label := ((j.pieces.find? (·.sec.index == s.sect)).map Piece.label).getD ""
  ⟨s.name,s.info,index m label,addr m label + s.value,s.size⟩

def symbols (j : Job) (m : Map) : List Symbol :=
  [⟨[],0,0,0,0⟩] ++ j.exports.map (definition j m)

def chunks (j : Job) (m : Map) : List Chunk :=
  let names := j.exports.map Objects.Symbol.name
  let strings := j.soname :: names
  let strtab := pool strings
  let symtab := (symbols j m).indexed.flatMap fun (i,s) => symbolCells strings (24*i) s
  let tags := [(14,offset j.soname strings),(5,addr m ".dynstr"),(10,strtab.length),
    (6,addr m ".dynsym"),(11,24),(4,addr m ".hash"),(0x6ffffef5,addr m ".gnu.hash"),(0,0)]
  let payload := j.pieces.map fun p =>
    Chunk.mk p.label 1 p.sec.flags p.align 0 "" 0 (literalCells 0 p.content)
  [⟨".dynstr",3,2,1,0,"",0,literalCells 0 strtab⟩,
   ⟨".dynsym",11,2,8,24,".dynstr",1,symtab⟩,sysv names.length,gnu 1 names] ++ payload ++
  [⟨".dynamic",6,3,8,16,".dynstr",0,words 8 (tags.flatMap fun (k,v) => [k,v])⟩]

def plan (j : Job) := layout (chunks j (layout (chunks j [])).spots)

def expected (j : Job) : List Relr.Dynamic.DynSym :=
  (symbols j (plan j).spots).map fun s => ⟨s.name,s.info,0,s.shndx,s.value⟩

/-- Demand a physical lookup entry for each planned export. The dynamic
reader recovers the directory and hash chains from PT_LOAD and PT_DYNAMIC. -/
def Publishes (j : Job) (o : Relr.Dynamic.Dso) :=
  o.dir.soname = j.soname ∧ o.dir.needed = [] ∧ o.raw = expected j ∧
  o.rs = [] ∧ Relr.Dynamic.publicIndices o.symbols = List.range' 1 j.exports.length

instance (j : Job) (o : Relr.Dynamic.Dso) : Decidable (Publishes j o) := by
  unfold Publishes
  infer_instance

def Covered (j : Job) (o : Relr.Dynamic.Dso) :=
  let m := (plan j).spots
  ∀ p ∈ j.pieces, ∃ s ∈ m, s.pos = addr m p.label ∧ s.pos % p.align = 0 ∧
    s.chunk.body = literalCells 0 p.content ∧
    Relr.Mapping.mapRange o.dir.ss o.src.bytes.size s.pos p.content.length = some s.pos

instance (j : Job) (o : Relr.Dynamic.Dso) : Decidable (Covered j o) := by
  unfold Covered
  infer_instance

structure Certificate (j : Job) (b : ByteArray) where
  obj : Relr.Dynamic.Dso
  source : obj.src = ⟨b,0,none⟩
  published : Publishes j obj
  covered : Covered j obj
  present : (plan j).Present b

def audit (j : Job) (b : ByteArray) : Except String (Certificate j b) := do
  let ⟨o,src⟩ ← Relr.Dynamic.readObject ⟨b,0,none⟩
  if pub : Publishes j o then
    if ok : (plan j).Present b then
      if spans : Covered j o then return ⟨o,src,pub,spans,ok⟩
      throw "unmapped contribution"
    throw "changed ELF field or payload"
  throw "dynamic publication differs"

def link (j : Job) : Except String ByteArray := do
  let some b := (plan j).build | throw "invalid dynamic layout"
  let _ ← audit j b
  return b

end LinkReference.Dynamic
