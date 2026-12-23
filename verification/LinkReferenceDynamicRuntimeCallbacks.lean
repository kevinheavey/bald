import LinkReferenceDynamicRuntimeFragments
import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicArrays

/-! The three callback arrays are independently placed. Match their
application entries in input priority order. The system startup files
can add an entry before unnumbered application callbacks, after the
numbered priorities. Locate that entry by its code and check its slot
separately. Fini walks the resulting table in reverse. -/
namespace LinkReference.Dynamic.RuntimeCompare
namespace Startup
open Relr.Elf Relr.Mapping
open Relr.Dynamic.Runtime (Record)
open LinkArrays (Family)

variable {b d : ByteArray}

def offset (gap : Option Nat) (i : Nat) :=
  match gap with
  | none => i
  | some g => if i < g then i else i+1

end Startup

end LinkReference.Dynamic.RuntimeCompare
