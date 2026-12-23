import LinkReferenceDynamicInput
import LinkReferenceDynamicPatch
import DynPltX86Image

/-! The tags and sections of the lookup tables that a hash style asks for. -/
namespace LinkReference.Dynamic.HashStyle
open Relr.Dynamic.HashIndex (gnuHash)

def Matches (style : HashStyle) (m : Map) (ts : Relr.Elf.Tags) :=
  ts.lookup 4 = (if style == .gnu then none else some (addr m ".hash")) ∧
  ts.lookup 0x6ffffef5 = (if style == .sysv then none else some (addr m ".gnu.hash"))

end LinkReference.Dynamic.HashStyle
