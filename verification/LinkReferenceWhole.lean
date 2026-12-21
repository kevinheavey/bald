import LinkReferenceInput

/-! An ordered prefix of ordinary objects and mandatory archives, before
the optional lazy group. The linker assigns file numbers to objects, never
to archive headers or special members. -/
namespace LinkReference
open LinkObjects Relr.Elf

def isArchive (b : ByteArray) : Bool := (b.extract 0 8).data == "!<arch>\n".toUTF8.data

namespace Whole

def hasIndex (b : ByteArray) : Bool :=
  let name := (b.extract 8 24).data
  name == "/               ".toUTF8.data || name == "/SYM64/         ".toUTF8.data

/-- A whole archive need not have an index. If present, the index
must agree with the actual members, just as in a lazy archive. -/
def members (b : ByteArray) (base : Nat) (mode : ReadMode := .reference) : ResultOf (List ByteArray) := do
  if hasIndex b then return ← archiveMembers b base mode
  need (isArchive b) "bad archive magic"
  let (names,pos) ← Ar.memberStart b 8
  let ms ← Ar.scan b mode names ((b.size-pos)/60) base pos
  return ms.map Ar.Member.data

inductive Input where
  | object (b : ByteArray)
  | archive (b : ByteArray)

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
