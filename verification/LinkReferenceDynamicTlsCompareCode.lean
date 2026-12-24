import LinkReferenceDynamicTlsRuntime
import LinkReferenceDynamicRuntimeMapping

/-! Locate each exported function independently. Compare all its bytes
outside the input TLS sequences, then decode each sequence and its
resolver from the other image's own load map and symbol table. -/
namespace LinkReference.Dynamic.TlsCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic (memory)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Dynamic.PltX86 (rip disp fits)
open TlsUse (Use Model RowsAt viaGot resolverName loader)

theorem begins (m : File) (p : Nat) : p ≤ opcode m p := by
  unfold opcode
  split <;> omega

end LinkReference.Dynamic.TlsCompare
