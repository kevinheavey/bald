import LinkArchiveChosen
import LinkWorkerCaller

/-! Link all selected files using the record policy computed from
the request and the size of the joined name table. No mode input. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive Archive.Cache
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem link_scheduled {r : Request} {out : ByteArray} (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (Defining.FitsFiles j → (activeRows r j).length ≤ Std.Usize.max →
      ∀ f, NameInputs f r j → Unambiguous j.source.input f → ∀ bits,
        let t := fromInput j.source.input f bits
        t.Fits → ∀ table, t.Built table → ∀ p : Archive.Cache.Publication, p.Valid r j →
          ∀ enabled flags (e : Worker.Recording) seed,
            Indexed table f bits p enabled flags (e.mode seed r j) r j out) := by
  obtain ⟨j,ready,_⟩ := linked ok
  refine ⟨j,ready,?_⟩
  intro files size f input clear bits t fit table built p valid enabled flags e seed
  obtain ⟨j',ready',run⟩ := link_indexed (e.mode seed r j) ok host
  have same : j' = j := by rw [ready] at ready'; cases ready'; rfl
  subst j'
  exact run files size f input clear bits fit table built p valid enabled flags

end LinkReference.Batch
