import LinkReferenceDynamicRuntimeSharedSites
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
import LinkReferenceDynamicRuntimeCallbacks
import LinkReferenceDynamicTlsRuntimeProofs
import LinkReferenceDynamicTlsCompareProofs
import LinkReferenceDynamicTlsStaticProofs

/-! Independent shared objects can number their modules differently,
place their slots in a different order, and put descriptors in different
relocation tables. Each private IE or descriptor access still uses
the same offset within the calling thread's own block. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Elf
open Relr.Dynamic.Runtime (Config Call)
open Relr.Dynamic.Tls (Block initialMemory)
open TlsLocal (StaticAccess)
open TlsCompare (initial)

variable {b : ByteArray} {v : Template} {ref : Bool} {keys : List Variable} {cfg : Config} {u : StaticAccess}
  {p : Position}

theorem staticBinding (o : Relr.Dynamic.Mixed.Image) (p : Position) (u : StaticAccess) :
    (staticUse o p u).direct = u.direct ∧ (staticUse o p u).key.target = u.key.target := by
  unfold staticUse
  split <;> rename_i h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [StaticAccess.direct,h.1.1]
    decide
  · exact ⟨rfl,rfl⟩

end LinkReference.Dynamic.RuntimeCompare.Shared
