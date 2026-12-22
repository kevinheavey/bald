import LinkReferenceDynamicExecTls
import Std.Data.HashMap.Basic

/-! Keep the identities of input definitions, including private
functions. A name is a hint for finding the corresponding code or
storage in a second image. These labels never enter the dynamic ABI. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Elf.Objects

structure RuntimeLabel where
  name : Name
  kind : Nat
  label : String
  offset : Nat
  size : Nat
  inferred : Bool
  deriving DecidableEq

/-- Handwritten STT_FUNCs may omit .size. Stop at the next function or
object in that same input section, or at the end of the contribution.
The resulting extent bounds a comparison. The exported size stays zero. -/
def boundary (s : Objects.Symbol) (n : Nat) (symbols : List Objects.Symbol) :=
  symbols.foldl (fun stop t =>
    if t.sect == s.sect && (t.kind == 1 || t.kind == 2) && s.value < t.value then
      min stop t.value else stop) n

def runtimeLabels (files : List FileInfo) (groups : List (String × List Packing.Piece)) :
    List RuntimeLabel := Id.run do
  let mut bases : Std.HashMap Nat (String × Nat × Nat) := {}
  for (label,xs) in groups do
    for x in xs do
      bases := bases.insert x.part.block.id (label,x.addr,x.part.size)
  let mut labels := []
  for (i,f) in files.indexed do
    for s in f.symbols do
      if s.name.isEmpty || ![1,2,6].contains s.kind then continue
      let some (label,off,n) := bases[s.sect + LinkIndex.stride * i]? | continue
      if s.value+s.size > n then continue
      if s.size > 0 then
        labels := RuntimeLabel.mk s.name s.kind label (off+s.value) s.size false :: labels
      else if s.kind == 2 && label == ".text" && s.value < n then
        let stop := boundary s n f.symbols.toList
        labels := RuntimeLabel.mk s.name 2 label (off+s.value) (stop-s.value) true :: labels
  -- Preserve the exact extent of an input RELRO contribution even if
  -- its only symbol is the anonymous STT_SECTION. This bounds tables
  -- of local function pointers whose data address has no public name.
  for (label,xs) in groups do
    if label == ".data.rel.ro" then
      for x in xs do
        if x.part.size > 0 then
          labels := RuntimeLabel.mk [] 3 label x.addr x.part.size false :: labels
  return labels.reverse

end LinkReference.Dynamic
