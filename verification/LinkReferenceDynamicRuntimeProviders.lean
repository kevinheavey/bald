import LinkReferenceDynamicRuntimeVariables
import LinkReferenceDynamicRuntimeTls

/-! The TLS providers of a profile. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Tls (Module lookup)
open Relr.Dynamic.Mixed (Image)
open Relr.Store (read)

def Modules (x : Subject) (keys : List Variable) (ms : List Module) :=
  ms.map (·.name) = x.modules.map (·.name) ∧
  (ms.map (·.id)).Nodup ∧ (∀ m ∈ ms, TlsUse.Runtime.Supplied m) ∧
  ∀ k ∈ keys, k.Won ms

instance (x keys ms) : Decidable (Modules x keys ms) := by unfold Modules; infer_instance

def variables (x : Subject) := (TlsUse.names x.imports).mapM (select x.modules)

end LinkReference.Dynamic.RuntimeCompare
