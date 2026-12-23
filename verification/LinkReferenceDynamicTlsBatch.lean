import LinkReferenceDynamicTlsLibrary

/-! Allocate named TLS slots after ordinary GOT pointers. Both use
one GOT, including under RELRO. The TLS relocations also participate
in the layout pass that assigns RELATIVE addends and frame addresses. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf
open Relr.Dynamic.Tls (Module)
open Relr.Dynamic.Runtime (Record)

def target (m : Map) (us : List Use) (s : Slot) (base : Nat) :=
  addr m ".got" + (base+offsetOf us s)

end LinkReference.Dynamic.TlsUse
