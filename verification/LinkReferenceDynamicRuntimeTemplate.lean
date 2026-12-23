import LinkReferenceDynamicRuntimeCallbacks

/-! Compare a variant-II executable TLS template as the loader sees
it. A zero-filled suffix does not consume file bytes and can overlap
ordinary data in virtual coordinates. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsLocal (segment)

structure Template where
  filesz : Nat
  size : Nat
  align : Nat
  data : List Nat

def Template.init (v : Template) :=
  v.data ++ List.replicate (v.size-v.filesz) 0

end LinkReference.Dynamic.RuntimeCompare
