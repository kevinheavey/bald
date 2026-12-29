import DriverPreparedPair
import DriverClassPrepNative

/-! The classifier runs on the ordered files and packed COMDAT result of
the same stripped caller as resolve_mid. Even the early return, which
does not inspect the mask, carries the two absent mask entries. -/
open Aeneas Aeneas.Std Result bald_elf_finish_resolution
open bald_layout_bin_classify
namespace LinkReference.Equivalence.DriverPreparedPair
open CoreLink (Files Snapshot)
open DriverProductionObserve (Native Entry Intake paths)
open DriverProductionRoot (Front calls expand Raw)
open DriverProductionGuards (Inspect)
open DriverFreshExits (argv)
open DriverComdatPrep (untouched)
open DriverWinnerGate (View Agreement)
open DriverClassPrep (typed Batch observe table)
open DriverEarlyClassify (force headers)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {σ : Type} [Foreign σ] [Calls σ] {T : LinkRoutes.Types}
  {W ε G P R D L : Type} (a : DriverShardPrep.Gathering (typed T σ) W)
  (v : View (typed T σ)) (q : DriverComdatPrep.Projection (typed T σ) ε)
  (k : DriverClassPrep.Projection T σ) (t : LinkRoutes.Calls (typed T σ))
  (layout : T.Settings → Bool) (tests : Inspect (typed T σ))
  {r : Native (typed T σ) ε G P R D L} {front : Front (typed T σ)} {fs : Files}
  {bytes : T.Object → ByteArray} {x : T.Settings} {route : String → Nat}

/-- Argument projections for the reached call. The mask comparison is
per occurrence, including absent masks. No return value is stipulated. -/
structure Classifier (r : Native (typed T σ) ε G P R D L)
    (g : G) (pop : P) (d : T.Dropped) where
  xs : Batch σ
  slice : k.slice (r.objects pop) = some xs
  rows : xs.val = (r.objects pop).map k.file
  masks : (k.masks d).val.map (fun m => m.map (·.val)) = q.masks d
  icf : (k.context (r.settings g)).icf = DriverRouteEvidence.Witness.j1.finish.icf.isSome
  native : (r.classify pop).toOption = observe (k.context (r.settings g)) xs (k.masks d)

/-- All four preparation gates for the same Prepared. The section-count
obligation is local to an eager reader, before the load. -/
theorem preparedPair (reads : DriverScopeDisk.Reads fs .caller)
    (workers : DriverProductionObserve.Reads front fs x bytes)
    (intake : Intake r front fs x) (transfer : DriverComdatPrep.Transfer q r fs bytes)
    (settings : ∀ state, (DriverGnuDomain.inv.interpret argv : Snapshot _).run fs = .ok state →
      layout x = state.job.gc)
    (resolve : ∀ g pop, Entry r fs argv g pop →
      Nonempty (Resolve a v q (table k t) layout tests r bytes route g pop))
    (retained : ∀ i (hi : i < paths.length) b, fs.read paths[i] = some b →
      ∀ u, front.eager x i paths[i] b = some u →
        (k.file u).sections.val.length = Relr.Elf.number b 60 2)
    (classify : ∀ g pop, Entry r fs argv g pop → ∀ d, r.comdat pop = .ok d →
      Nonempty (Classifier q k r g pop d)) :
    let c := installed a v q (table k t) layout tests
    ∃ g pop batch, Entry r fs argv g pop ∧ r.settings g = x ∧
      expand front fs (r.settings g) paths = some batch ∧ r.objects pop = batch.map Raw.object ∧
      ∃ p : DriverProductionObserve.Prepared (calls front c) (r.settings g) (r.objects pop),
        p.dropped = q.pack (untouched 2) ∧ c.kept p.dropped = (fun _ _ => true) ∧
        p.classes = none ∧ r.globals pop = .ok p.shards ∧ r.comdat pop = .ok p.dropped ∧
        Agreement v route (r.winners pop) p.winners ∧ r.classify pop = .ok p.classes ∧
        (k.masks p.dropped).val = [none,none] ∧
        ∃ xs : Batch σ, k.slice (r.objects pop) = some xs ∧ xs.val = (r.objects pop).map k.file ∧
          let ctx := k.context (r.settings g)
          classify_all ctx.par ctx.storage xs (k.masks p.dropped) ctx.debug ctx.scripts ctx.naming
            (force ctx.icf (xs.val.map headers)) = ok (.Ok none) := by
  obtain ⟨g,pop,batch,e,cmd,opened,files,_,_,mask,live,make⟩ :=
    pilot a v q (table k t) layout tests reads workers intake transfer settings resolve
  obtain ⟨s⟩ := classify g pop e _ mask
  have kept := retainedRows (x := x) (front := front) (fs := fs) (batch := batch)
    (by rw [← cmd]; exact opened) (fun u => (k.file u).sections.val.length) retained
  have hand : DriverClassPrep.Handoff k r front g pop s.xs fs batch :=
    ⟨reads,opened,files,kept,s.slice,s.rows,s.icf⟩
  obtain ⟨cls,answer,raw⟩ := DriverClassPrep.positiveClass k t r front g pop hand
    (q.pack (untouched 2)) _ rfl
  obtain ⟨p,drop,val,glob,comdat,win,native,_⟩ :=
    make none cls (s.native.trans (answer.trans cls.symm))
  refine ⟨g,pop,batch,e,cmd,opened,files,p,drop,by rw [drop]; exact live,
    val,glob,comdat,win,native,?_,s.xs,s.slice,s.rows,?_⟩
  · rw [drop]
    exact absentPair q (fun m : alloc.vec.Vec Bool => m.val) s.masks
  · rw [drop]
    exact raw

#print axioms preparedPair
end LinkReference.Equivalence.DriverPreparedPair
