import LinkReferenceDynamicInput
import LinkReferenceDynamicPatch
import DynPltX86Image
import LinkReferencePropertyAudit

/-! The access that a program header allows. -/
namespace LinkReference.Dynamic.Protection
open Relr.Mapping Relr.Elf Relr.Dynamic

def flags (b : ByteArray) (i : Nat) :=
  number b (number b 32 8 + i*56 + 4) 4

end LinkReference.Dynamic.Protection
