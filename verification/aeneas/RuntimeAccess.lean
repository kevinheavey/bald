import KindFlags

/-! Read the output flags and the two distinct threading modes back
from backend options. These facts also apply to options built directly. -/
open Aeneas Aeneas.Std Result kind kind.policy_input runtime
open Wasm.Kind
namespace Wasm.Runtime

def outputFlags (o : Options) := flags (.Ok o.module.kind)

def thread (o : Options) : ThreadRequests :=
  match o.threading with
  | .Single => ⟨false,false⟩
  | .Cooperative => ⟨false,true⟩
  | .SharedMemory => ⟨true,false⟩

def tls (o : Options) := (thread o).shared_memory || (thread o).cooperative

theorem access (o : Options) :
    o.relocatable = ok (outputFlags o).relocatable ∧
    o.shared = ok (outputFlags o).shared ∧
    o.pic = ok (prefer (outputFlags o)) := by
  cases h : o.module.kind <;> simp [Options.relocatable,Options.shared,Options.pic,
    h,outputFlags,flags,prefer,OutputKind.relocatable,OutputKind.shared,OutputKind.pic,
    OutputKind.Insts.CoreCmpPartialEqOutputKind.eq,Discriminant.read_discriminant,
    OutputKind.read_discriminant]

theorem threading (o : Options) :
    o.shared_memory = ok (thread o).shared_memory ∧
    o.cooperative_threading = ok (thread o).cooperative ∧
    o.multithreaded = ok (tls o) := by
  cases h : o.threading <;> simp [Options.shared_memory,Options.cooperative_threading,
    Options.multithreaded,thread,tls,h,Threading.Insts.CoreCmpPartialEqThreading.eq,
    Discriminant.read_discriminant,Threading.read_discriminant]

#print axioms access
#print axioms threading
end Wasm.Runtime
