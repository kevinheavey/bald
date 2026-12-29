import DriverNamedBytes
import DriverDeliveredHeaders

/-! Invert the ordinary no-ID commit for one fresh destination.
The filesystem, working entry, rename result and warning count belong
to this execution. In particular the caller need not supply an image,
successful writer calls, a job execution or a second successful disk. -/
namespace DriverNamedBytes
open LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverCommittedField DriverProductionPublish DriverDeliveredHeaders
open DriverProductionHeaders Aeneas.Std

variable {i : Between} (c : Calls i.types) (options : i.Settings → LinkFinish.Options)
local notation "driver" => route c options

/-- Recover the same write, all six calls and an execution returning the
destination bytes. Static mode constrains only the contents of a returned
dynamic job. Its success, like that of every other job, follows from commit. -/
theorem commit (named : i.Settings → String) (fatal : i.Settings → Bool)
    {files args x t l}
    (chosen : (driven driver).select files args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (off : (options x.settings).buildId = none)
    (staticMode : ∀ ds, c.dynamic x.settings x.files x.binding l.1 l.2 = some ds → ds = [])
    {fs out : Publish.Disk} {working : String} {count : U64} {renameOk : Bool}
    (distinct : named x.settings ≠ working) (fresh : fs (named x.settings) = none)
    (done : run fs working (named x.settings) (fatal x.settings) count renameOk
      (Stage.link driver files args) = some out) :
    renameOk = true ∧ (fatal x.settings = false ∨ count = 0#u64) ∧
    out working = none ∧
    (∀ p, p ≠ working → p ≠ named x.settings → out p = fs p) ∧
    out (named x.settings) = (driven driver).write x t l ∧
    ∃ b one frames tables headers,
      out (named x.settings) = some b ∧
      Static (i := i) c x l b.size one frames tables headers ∧
      (∃ ticks log, DriverAppliedJobs.applyJobs (queue one frames tables headers)
        (zeros b.size) ticks = some (log,b)) ∧
      (Apart (stages one frames tables headers) →
        ∀ ticks log data, DriverAppliedJobs.applyJobs (queue one frames tables headers)
          (zeros b.size) ticks = some (log,data) → data = b) := by
  obtain ⟨same,gate⟩ := criterion c options named fatal chosen scanned placed off
    distinct fresh count renameOk
  obtain ⟨written,quiet,renamed⟩ := gate.mp (Option.isSome_iff_exists.mpr ⟨out,done⟩)
  obtain ⟨_,_,gone,_,_,frame⟩ := successful distinct fresh done
  obtain ⟨b,w⟩ := Option.isSome_iff_exists.mp written
  obtain ⟨one,ds,fr,ts,hs,size,inputs,dyn,frames,tables,headers,exec⟩ :=
    recover (c := c) (t := t) w
  obtain rfl := staticMode ds dyn
  have calls : Static (i := i) c x l b.size one fr ts hs :=
    ⟨size,inputs,dyn,frames,tables,headers⟩
  exact ⟨renamed,quiet,gone,frame,same out done,b,one,fr,ts,hs,(same out done).trans w,
    calls,exec,fun apart _ _ _ h => Option.some.inj ((scheduled calls apart h t).symm.trans w)⟩

#print axioms commit
end DriverNamedBytes
