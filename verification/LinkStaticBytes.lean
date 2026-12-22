import LinkObjects

/-! Private ELF64 input copies retain physical section numbers. -/
namespace LinkReference.StaticBytes
open Relr.Elf Relr.Elf.Objects

def put (b : ByteArray) (p n value : Nat) : ByteArray := Id.run do
  let mut out := b
  for i in [:n] do
    out := out.set! (p+i) (value >>> (8*i)).toUInt8
  return out

/-- Changing the section directory must not overwrite section data. -/
def directory (b : ByteArray) (f : FileInfo) : Bool :=
  let sh := number b 40 8
  let stop := sh + 64*f.sections.size
  sh ≥ 64 && stop ≤ b.size &&
    f.sections.all fun s => s.kind == 0 || s.kind == 8 || s.size == 0 ||
      (s.start+s.size ≤ b.size && (s.start+s.size ≤ sh || stop ≤ s.start))

end LinkReference.StaticBytes
