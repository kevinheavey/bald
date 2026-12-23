import LinkReferenceDynamicRuntimeUnwind
import LinkReferenceDynamicSource

/-! Check each exception table of the source plan where the image has it. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Dynamic.Runtime (Record permission)
open Relr.Dynamic.Mixed (Image)
open TlsCompare (initial)

def sources (x : Subject) := x.exceptions.flatMap fun e =>
  e.records.map fun r => Source.mk e.language e.cie e.slot r

def Source.Installed (a : Source) (o : Image) (rs : List Record) (d : Directory) (stop p : Nat) :=
  let n := a.body.payload.length
  Mapped o rs p n ∧ permission o p n 2 = true ∧ permission o p n 1 = false ∧
  (p+n ≤ d.address ∨ d.address+12+8*d.rows.length ≤ p) ∧
  (p+n ≤ d.frame ∨ stop ≤ p) ∧ a.loaded p (initial o) = a.data

instance Source.decideInstalled (a : Source) (o rs d stop p) :
    Decidable (a.Installed o rs d stop p) := by
  unfold Source.Installed
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
