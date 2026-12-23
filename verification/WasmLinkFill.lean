import CoreLinkCodec
import WasmLinkReloc

/-! Put the numbers of relocations in their fields. -/
namespace WasmLink
open CoreLink

/-- The field with its number in the fewest bytes. An index of a type is also read as
a signed number, in block types and heap types, and only a padded one reads the
same both ways: 64 would be the byte 0x40, which stands for -64 there. -/
def Rule.short (r : Rule) (v : Int) : ByteArray :=
  if r.field.signed ∨ r.targets.isEmpty then putSigned (r.field.number v) else putUnsigned (r.field.number v).toNat

/-- A number in the fewest bytes, or in all that the relocation reserves. -/
def Rule.encode (r : Rule) (short : Bool) (v : Int) : ByteArray :=
  if short ∧ r.field.leb then r.short v else ⟨(r.field.encode v).toArray⟩

/-- Copy `b` from `done`, with a new number in each field. -/
def fillFrom (short : Bool) (b : ByteArray) (value : Fixup → Result Int) :
    List Fixup → Nat → ByteArray → Result ByteArray
  | [], done, out => return out ++ b.extract done b.size
  | fx :: rest, done, out =>
    match rule fx.kind with
    | none => .error s!"unsupported relocation type {fx.kind}"
    | some r => do
      let v ← value fx
      require (r.fits false v) s!"relocation type {fx.kind} at {fx.offset} is out of range: {v}"
      fillFrom short b value rest (fx.offset+r.field.width) (out ++ b.extract done fx.offset ++ r.encode short v)

/-- `b` with a new number in each field. -/
def fillFields (short : Bool) (b : ByteArray) (fixups : Array Fixup) (value : Fixup → Result Int) : Result ByteArray :=
  fillFrom short b value fixups.toList 0 (ByteArray.emptyWithCapacity b.size)

end WasmLink
