import LinkReferenceDynamicRuntimeVariables
import LinkReferenceDynamicRuntimeTemplate
import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicRuntimeImage
import LinkReferenceDynamicRuntimeFields
import LinkReferenceDynamicRuntimeGroup
import LinkReferenceDynamicRuntimeValues
import LinkReferenceDynamicRuntimeLibrary
import LinkReferenceDynamicRuntimeLibraryTls
import LinkReferenceDynamicRuntimeRoutines
import LinkReferenceDynamicIbt
import LinkReferenceDynamicTlsCompareCode

/-! TLS in a language DSO. Named accesses can bind inside this object
or elsewhere in the namespace. Private GD and LD use a module-only
relocation, with a fixed second word, even in a preemptible DSO. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)
open TlsUse (Use viaGot)

variable {b : ByteArray}

/-- GNU ld can use the IE cell of a private definition in place of
its descriptor. The rewritten call must be exactly a two-byte NOP. -/
def staticUse (o : Image) (p : Position) (u : TlsLocal.StaticAccess) :=
  if u.key.form == .desc && u.key.target.isSome && peek 3 (initial o) (p.pc u.field-3) == 0x058b48 then
    {u with key := {u.key with form := .ie}, before := [0x48,0x8b,5], after := [0x66,0x90]}
  else u

end LinkReference.Dynamic.RuntimeCompare.Shared
