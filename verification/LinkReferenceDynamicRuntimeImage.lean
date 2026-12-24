import LinkReferenceDynamicLibcObjects
import LinkReferenceDynamicTlsBatch
import LinkReferenceDynamicTlsScope
import LinkReferenceDynamicCopy
import LinkReferenceDynamicRuntimeIndex
import LinkReferenceDynamicIbt
import LinkReferenceDynamicTlsCompareCode

/-! The place of an input name in a loaded file. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf Relr.Mapping
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record records permission)
open Relr.Dynamic.PltX86 (rip fits disp)
open TlsCompare (initial)
open Relr.Store (read)

structure Position where
  label : RuntimeLabel
  address : Nat
  deriving DecidableEq

def Position.pc (p : Position) (off : Nat) := p.address + (off-p.label.offset)

end LinkReference.Dynamic.RuntimeCompare
