import LinkArchiveFill
import LinkArchiveCapacity
import LinkArchivePublished
import LinkWorkerScheduled

/-! Start with routed definition names and a successful fresh link.
Construct the unfiltered partition and publish all selected file slots.
The caller still chooses the bucket function, the retained lookups and
whether keyed numbering is enabled. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive Archive.Cache
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

theorem link_assembled {r : Request} {out : ByteArray} (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (Defining.FitsFiles j → (activeRows r j).length ≤ Std.Usize.max →
      ∀ f, NameInputs f r j → Unambiguous j.source.input f →
        Catalog.Room (providers j.source.input).length → ∀ bits home shell,
          let t := fromInput j.source.input f bits
          ∃ table, assemble home t shell = .ok table ∧ t.Built table ∧
            ∀ keep enabled flags (e : Worker.Recording) seed,
              let p := Archive.Cache.Publication.publish j t keep
              useKeys table enabled (p.retained t table f r) r j = enabled ∧
              Indexed table f bits p enabled flags (e.mode seed r j) r j out) := by
  obtain ⟨j,ready,run⟩ := link_scheduled ok host
  refine ⟨j,ready,?_⟩
  intro files size f input clear room bits home shell t
  have fit : t.Fits := Catalog.sufficient (by simpa [t,fromInput] using room)
  obtain ⟨table,built,valid,full,_,_⟩ := assembled fit home shell
  refine ⟨table,built,valid,?_⟩
  intro keep enabled flags e seed p
  have pub := Archive.Cache.Publication.publish_valid ready files t keep
  refine ⟨?_,run files size f input clear bits fit table valid p pub enabled flags e seed⟩
  have count := Archive.Cache.Publication.full_count ready files t table f keep
  simp [useKeys,p,full,count,useful]

end LinkReference.Batch
