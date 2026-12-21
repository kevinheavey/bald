import LinkReferenceInput

/-! An ordered prefix of ordinary objects and mandatory archives, before
the optional lazy group. The linker assigns file numbers to objects, never
to archive headers or special members. -/
namespace LinkReference
open LinkObjects Relr.Elf

namespace Whole

/-- A whole archive need not have an index. If present, the index
must agree with the actual members, just as in a lazy archive. -/
def regularMembers (b : ByteArray) (base : Nat) (mode : ReadMode := .reference) : ResultOf (List ByteArray) := do
  if hasIndex b then return ← archiveMembers b base mode
  need (isArchive b) "bad archive magic"
  let (names,pos) ← Ar.memberStart b 8
  let ms ← Ar.scan b mode names ((b.size-pos)/60) base pos
  return ms.map Ar.Member.data

def members (a : Archive) (base : Nat) (mode : ReadMode := .reference) : ResultOf (List ByteArray) :=
  match a with
  | .regular b => regularMembers b base mode
  | .thin b fs => Thin.members b fs base true mode

inductive Input where
  | object (b : ByteArray)
  | archive (b : Archive)

/-- Preserve command-line order. Section GC and COMDAT selection
subsequently operate on these members like any other regular input. -/
def expand (base : Nat) : List Input → optParam ReadMode .reference → ResultOf (List ByteArray)
  | [], _ => pure []
  | .object b :: xs, mode => do return b :: (← expand (base+1) xs mode)
  | .archive b :: xs, mode => do
    let ms ← members b base mode
    return ms ++ (← expand (base+ms.length) xs mode)

end Whole
end LinkReference
