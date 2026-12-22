import LinkArchiveNames
import LinkEagerPlaced

/-! Feed the archive directory to both passes of the fresh linker.
A catalog describes the routed definitions and provider flags, even
when none of its members was selected. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive.Catalog
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

structure NameInputs (f : Archive.Hashes) (r : Request) (j : Job) : Prop where
  lengths : Encodable r j
  stamps : f.Separates r j
  count : (spellings r j).dedup.length < 2^32
  shards : ∀ i < 16,
    ((spellings r j).dedup.filter fun x => Keys.shardIndex (f.hash x) == i).length ≤ 2^28
  fallback : ∀ x ∈ inputs r j, ∀ y ∈ inputs r j, x.bytes = y.bytes →
    x.weak = y.weak ∨ ∃ defn, lookup j.source.input (key x.bytes) = some defn

variable {f : Archive.Hashes} {t : Archive.Catalog} {r : Request} {j : Job} {out : ByteArray}
    {ks : Archive.Retention}

theorem NameInputs.directory (input : NameInputs f r j) (fit : t.Fits)
    (saved : t.Retains f ks r j) : NameTable (t.metadata f ks) t.limit t.widths r j where
  toFaithful := fit.faithful input.lengths saved input.stamps
  shards := by simp [widths]
  aligned := fit.limit
  fit := input.count
  fallback := input.fallback
  ranges := by
    intro bs _ keyed
    obtain ⟨lo,hi,_⟩ := fit.ranged (f.route bs) keyed.2.1
    exact ⟨lo,hi⟩

def ArchiveImage (t : Archive.Catalog) (f : Archive.Hashes) (ks : Archive.Retention)
    (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) (r : Request) (j : Job)
    (out : ByteArray) :=
  let d := t.metadata f ks
  (∀ seed, t.Built (t.build seed)) ∧
    (∀ table, t.Built table →
      scan table f ks t.limit r j = ok (occurrenceLabels d t.limit r j)) ∧
    PlacedImage false d t.limit t.widths flags mode r j out

theorem NameInputs.selected (input : NameInputs f r j) (fit : t.Fits)
    (saved : t.Retains f ks r j) (host : InCore r) (files : Defining.FitsFiles j)
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) :
    ArchiveImage t f ks flags mode r j out := by
  have data := input.directory fit saved
  have checked := (checked_iff ready host.inMemory data.toFaithful flags).mpr input.lengths
  exact ⟨built t,fun _ h => fit.scanned h ready host.inMemory input.lengths saved,
    (selected_eager mode ready image host data checked input.shards files (strict := false)
      (by simp)).bound.placed ready image host.inMemory files⟩

theorem link_archive (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (Defining.FitsFiles j → ∀ f, NameInputs f r j →
      ∀ t : Archive.Catalog, t.Fits → ∀ flags,
        ArchiveImage t f Archive.empty flags mode r j out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun files _ input _ fit flags =>
    input.selected fit (disabled _ _ _ _) host files ready image flags mode⟩

end LinkReference.Batch
