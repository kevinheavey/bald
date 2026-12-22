import LinkBatchRouting
import LinkBatchFields
import LinkComdatWriters

/-! One native allocation supplies both writers for the whole link.
File labels and their interpretation are computed from the inputs.
No per-file proof of aliases or agreement is required. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

structure ScannedImage (ws : List Keys.Work) (old : Keys.Bases) (route : Router)
    (select : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray) : Prop where
  numbered : NumberedImage ws old (labelsFor route r) select r j l out
  shared : ∀ ms, r.members = .ok ms → ∀ p ∈ j.parts, p.zeroFill = false →
    ∀ idx b f sec, Origin (r.regular ++ ms) p idx b f sec →
      scanLabels route b f = ok (labelsFor route r idx) ∧
      ∀ g s, Reads (ws.map Keys.Work.shard) (labelsFor route r idx) idx f select j l g s →
        ∀ id ∈ s.row.val, ∃ o m,
          (destinations (ws.map Keys.Work.shard) (meaning route r j) select j l g)[id.val]? = some o ∧
          s.owners.val[id.val]? = some m ∧ Fields s id m (o.getD Binding.nullTarget)

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {ws : List Keys.Work} {old : Keys.Bases} {route : Router}

theorem scanned_for (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j)
    {run : SelectorFn} (pick : correct run j l) (queries : CompatibleQueries run j l) :
    ScannedImage ws old route run r j l out := by
  constructor
  · apply (all_parts ready image host pick).numbered partition
    intro ms archive p mem data idx b f sec src
    exact (reg.file host queries archive mem data src).1
  · intro ms archive p mem data idx b f sec src
    refine ⟨scan_labels host archive src route,?_⟩
    intro g s read id hit
    apply read.fields _ hit
    exact (reg.file host queries archive mem data src).2

theorem scanned_with (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j)
    {keep : Selection.Eliminate}
    (masked : Binding.InMemory r → keep (select j.source.input) = ok (unmasked j.source.input))
    {run : SelectorFn} (same : run j l = withMasks mode r keep j l) :
    ScannedImage ws old route run r j l out := by
  have pick : correct run j l := by
    unfold correct
    rw [same]
    exact resolvesUsing mode ready image host small masked
  let assign := GlobalValue.assign mode r j
  have eq : Equivalent run j l = Equivalent (usingAssignment keep assign) j l := by
    funext a b
    unfold Equivalent decision
    rw [same]
    rfl
  apply scanned_for ready image host partition reg pick
  intro k u v allowed
  rw [eq]
  exact fun g => (same_destination_iff ready image (masked host.inMemory) assign k u v g).mpr allowed

theorem scanned (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j)
    {keep : Selection.Eliminate}
    (masked : Binding.InMemory r → keep (select j.source.input) = ok (unmasked j.source.input)) :
    ScannedImage ws old route (withMasks mode r keep) r j l out :=
  scanned_with mode ready image host small partition reg masked rfl

theorem link_scanned (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r)
    (partition : Partition ws old) (route : Router) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      Registered route (ws.map Keys.Work.shard) r j →
      ScannedImage ws old route (resolve mode r) r j (layout j) out) := by
  obtain ⟨j,ready,file⟩ := linked ok
  exact ⟨j,ready,fun small reg => scanned mode ready file host small partition reg (Comdat.surviving_ok ready)⟩

theorem audit_scanned (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : auditImage j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j) :
    ScannedImage ws old route (resolve mode r) r j l out :=
  scanned mode ready ((auditImage_iff ..).mp ok).2 host small partition reg (Comdat.surviving_ok ready)

theorem stripped_scanned (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : Stripped.audit j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j) :
    ScannedImage ws old route (resolve mode r) r j l out :=
  scanned mode ready ((Stripped.audit_iff ..).mp ok).2 host small partition reg (Comdat.surviving_ok ready)

theorem sharded_scanned (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j)
    {p : Comdat.Routing} (groups : Comdat.Compatible p ((select j.source.input).flatMap Object.groups)) :
    ScannedImage ws old route (sharded mode r p) r j l out :=
  scanned mode ready image host small partition reg (fun fits => Comdat.routed_ok ready fits groups)

end LinkReference.Batch
