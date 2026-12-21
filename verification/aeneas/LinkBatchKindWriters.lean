import LinkBatchPhysical
import LinkBatchNormalize
import LinkCommonKinds
import LinkCommonBatch

/-! The translated reader supplies both raw selectors. Run the complete
writer proof with physical declaration types and the native global IDs. -/
open Aeneas Aeneas.Std Result
open LinkLayout LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
open LinkBinding.Common
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {ws : List Keys.Work} {old : Keys.Bases} {route : Router}

theorem physical_selection (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) :
    withMasks mode r (nativeDefinitions r) j l = resolve mode r j l := by
  obtain ⟨ds,read,eq⟩ := Selection.native_catalog ready host
  funext g q weak
  cases q with
  | none => rfl
  | some k =>
    have fit : Interleaved.Bounded ds k := Interleaved.Bounded.input ready eq
    simp only [resolve,withMasks,usingAssignment,usingSelection,read,
      Selection.catalog_ok ready (Comdat.surviving_ok ready host),bind_ok,
      Interleaved.raw_select _ fit,eq]

theorem physical_scanned (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j) :
    ScannedImage ws old route (withMasks mode r (nativeDefinitions r)) r j l out :=
  scanned_with mode ready image host small partition reg (Comdat.surviving_ok ready)
    (physical_selection mode ready host.inMemory)

/-- The cached alternative obtains the COMMON size directly from the
returned Rust definition, independently of the normalized size table. -/
def physicalRequests (r : Request) : SelectorFn := fun j l g symbol weak =>
  match symbol with
  | none => ok (.resolved Binding.nullTarget)
  | some k => do
    let cs ← Selection.catalog (nativeDefinitions r) j.source.input
    let slots : Sections := Slice.from [] (by simp)
    Stream.pick (seed g cs.2) 0#usize slots (Selector.rows cs.1 k)
      (lookupAt l cs.2) weak (Stream.storageBase l k)

theorem physical_requests (ready : prepare r = .ok j) (host : Binding.InMemory r) :
    physicalRequests r j l = fromRequests j l := by
  obtain ⟨ds,read,eq⟩ := Selection.native_catalog ready host
  funext g q weak
  cases q with
  | none => rfl
  | some k =>
    have fit : Interleaved.Bounded ds k := Interleaved.Bounded.input ready eq
    simp only [physicalRequests,fromRequests,read,bind_ok,Stream.raw_pick _ _ _ fit,eq,catalog]

theorem physical_agrees (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64) :
    Agrees (withMasks mode r (nativeDefinitions r)) r j l out ∧ Agrees (physicalRequests r) r j l out := by
  constructor
  · apply all_parts ready image host
    unfold correct
    rw [physical_selection mode ready host.inMemory]
    exact resolves mode ready image host small
  · apply all_parts ready image host
    unfold correct
    rw [physical_requests ready host.inMemory]
    exact requests_correct ready image small

theorem link_physical (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      Agrees (withMasks mode r (nativeDefinitions r)) r j (layout j) out ∧
      Agrees (physicalRequests r) r j (layout j) out) := by
  obtain ⟨j,ready,file⟩ := linked ok
  exact ⟨j,ready,physical_agrees mode ready file host⟩

end LinkReference.Batch
