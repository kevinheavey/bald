import DriverCommonGatesPilot
import DriverKeptGateMasks

/-! Specialize the common execution to the slice read by
bald_undefined_collect::is_discarded. -/
namespace LinkReference.Equivalence.DriverCommonGates
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry paths)
open DriverProductionRoot (between Front calls Inputs Raw expand)
open DriverScopeJoin (Caller Execution)
open DriverKeptGate (Carrier Site masks observe vectors)
open DriverSuccessGates (Masks)
open DriverGatePair (Work leaves joined)
open DriverFreshExits (argv)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε A G P R D L O : Type}
  {r : Native T ε G P R D L} {j : Work (between T).types ε P R D O}
  {f : Front T} {t : Calls T} {g : G} {pop : P}
  {k : Carrier A Masks R} {slice : T.Dropped → Masks} {plan : Plan T ε A}
  {q : DriverComdatPrep.Projection T ε}
  {u : Caller (T := T) (joined (observe vectors k r) j)} {fs : CoreLink.Files}
  {batch : Inputs T.Object}
  {p : DriverProductionObserve.Prepared (calls f (pilotTable q t plan k slice r.binding))
    (r.settings g) (r.objects pop)}

/-- Keep the actual Execution, so its inputs, check and run lemmas
apply to the same return on which machine indices are interpreted. -/
theorem translated
    (entry : Entry {joined (observe vectors k r) j with run := u.run, expanded := u.expanded fs}
      fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths))
    (opened : expand f fs (r.settings g) paths = some batch)
    (files : r.objects pop = batch.map Raw.object)
    (h : DriverFinishGate.Ready r (leaves r j) pop p)
    (site : Site k r pop slice (t.collects (r.settings g)))
    (capture : site.finish p.dropped =
      (plan (r.settings g) (r.objects pop) p.dropped (r.winners pop)).finish)
    (view : q.masks = masks vectors ∘ slice)
    (diagnose : ∀ a, (reached p).raw = .ok a →
      let z := (reached p).job k (slice p.dropped) a
      t.undefined (r.settings g) (r.objects pop) (r.binding z)
          (DriverSuccessGates.kept (slice p.dropped)) =
        (r.diagnose pop z).toOption.map (fun _ => ())) :
    ∃ e : Execution u f (pilotTable q t plan k slice r.binding) fs,
      e.g = g ∧ e.pop = pop ∧ e.prep.dropped = p.dropped ∧
      ∀ z, r.bind e.pop = .ok z →
        k.read z = slice e.prep.dropped ∧
        ∀ i s : Std.Usize, DriverComdatPrep.kept (q.masks e.prep.dropped) i.val s.val = true ↔
          bald_undefined_collect.is_discarded (k.read z) i s = ok false := by
  have diag : ∀ a, (reached p).raw = .ok a →
      let z := (reached p).job k (slice p.dropped) a
      t.undefined (r.settings g) (r.objects pop) (r.binding z) ((observe vectors k r).kept z) =
        (r.diagnose pop z).toOption.map (fun _ => ()) := by
    intro a raw
    rw [DriverKeptGate.observed]
    simp only [Steps.job,k.recover]
    exact diagnose a raw
  let e := execution entry cmd opened files h site capture view diag
  refine ⟨e,rfl,rfl,rfl,?_⟩
  intro z bound
  have same := DriverKeptGate.payload p site h.comdat z bound
  refine ⟨same,?_⟩
  intro i s
  change DriverComdatPrep.kept (q.masks p.dropped) i.val s.val = true ↔ _
  have rows : q.masks p.dropped = masks vectors (k.read z) :=
    (congrFun view p.dropped).trans (congrArg (masks vectors) same.symm)
  rw [rows,← DriverKeptGate.flattened]
  exact DriverSuccessGates.retained _ _ _

#print axioms translated
end LinkReference.Equivalence.DriverCommonGates
