import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicRuntimeCallbacks

/-! The dynamic resolver is supplied by the ABI. State its contract at
the checked destinations so the same logical binding works for a copy,
a GOT slot or a personality pointer. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)

variable {b : ByteArray}

/-- A COPY used for a fundamental type must have both the ABI
version and the entire descriptor extent of that exact spelling.
For pointer types this includes the flags and pointee words. -/
theorem builtinCopy {o : Relr.Dynamic.Mixed.Image} {rs : List Record}
    {name version : Name} {p width : Nat}
    (abi : Cxx.builtins.lookup name = some (version,width)) (ok : Copy o rs name p) :
    let i := o.raw.findIdx (·.name == name)
    o.size i = width ∧ Relr.Dynamic.Runtime.permission o p width 1 = true ∧
      o.ver.entries[i]? = some (some ⟨version,false,some Cxx.stdlib⟩) ∧
      Record.mk p 5 i 0 false ∈ rs := by
  obtain ⟨_,_,_,_,v,size,region,_,row⟩ := ok
  exact ⟨by simpa [typeSize,abi] using size,by simpa [typeSize,abi] using region,
    by simpa [Cxx.typeVersion,abi] using v,row⟩

end LinkReference.Dynamic.RuntimeCompare
