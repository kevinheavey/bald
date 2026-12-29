import DriverClassPrep
import DriverEarlyClassifyConnect

/-! Install the translated classifier at the positive finish fork. The
population still owes its ordered object and discarded-mask projections.
In particular nothing here chooses winners or computes a COMDAT mask. -/
open Aeneas Aeneas.Std Result bald_elf_finish_resolution
open bald_layout_bin_classify bald_input_types
namespace LinkReference.Equivalence.DriverClassPrep
open DriverEarlyClassify (headers count force call early_return preLayout)
open DriverProductionObserve (Native paths)
open DriverProductionRoot (Front Inputs Raw calls expand)
open DriverScopeDisk (Reads)
open LinkRoutes (Types)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

abbrev Mask := Slice (Option (alloc.vec.Vec Bool))

structure Context (σ : Type) [Foreign σ] where
  par : bald_par.Par
  storage : bald_input_storage.LinkStorage (σ := σ)
  debug : bald_layout_bin_names.DebugOutput
  scripts : Option (bald_script_sections.Sections (σ := σ)) × Option (bald_script_sections.Sections (σ := σ))
  naming : bald_layout_bin_names.OrphanNaming (σ := σ)
  enabled : Bool
  late : Bool
  icf : Bool

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Batch (σ : Type) [Foreign σ] := Slice (ObjectFile (σ := σ))

def observe (c : Context σ) (xs : Batch σ) (d : Mask) :=
  preLayout _ c.enabled c.late c.icf (xs.val.map headers)
    (call c.par c.storage xs d c.debug c.scripts c.naming)

theorem serialReturn (c : Context σ) (xs : Batch σ) (d : Mask)
    (icf : c.icf = false)
    (lengths : xs.val.map (fun o => o.sections.val.length) = [8,6]) :
    classify_all c.par c.storage xs d c.debug c.scripts c.naming
      (force c.icf (xs.val.map headers)) = ok (.Ok none) ∧
    observe c xs d = some none := by
  have total : count (xs.val.map headers) = 14 := by
    simpa [count,Function.comp_def,headers] using congrArg List.sum lengths
  have run := early_return c.par c.storage xs d c.debug c.scripts c.naming c.icf
    (by simp [force,icf]) (by omega)
  refine ⟨run,?_⟩
  unfold observe preLayout
  split
  · rfl
  · unfold call
    rw [run]
    rfl

/-- Keep all the other table types, including the caller's Dropped. The
later bin receives the actual optional PreClass, including on other inputs. -/
abbrev typed (T : Types) (σ : Type) [Foreign σ] : Types :=
  {T with Classes := Option (PreClass (σ := σ))}

structure Projection (T : Types) (σ : Type) [Foreign σ] where
  context : T.Settings → Context σ
  file : T.Object → ObjectFile (σ := σ)
  slice : List T.Object → Option (Batch σ)
  masks : T.Dropped → Mask

variable {T : Types} (v : Projection T σ) (t : LinkRoutes.Calls (typed T σ))

def table : LinkRoutes.Calls (typed T σ) :=
  {t with classify := fun x us d => (v.slice us).bind fun xs =>
    observe (v.context x) xs (v.masks d)}

variable {ε G P R D L : Type} (r : Native (typed T σ) ε G P R D L)
  (f : Front (typed T σ)) (g : G) (pop : P)
  {disk : CoreLink.Files} {batch : Inputs T.Object}

/-- Only the metadata and arguments of this call, independent of the
other forks. The setting comes from the fixed stripped command. -/
structure Handoff (xs : Batch σ) (disk : CoreLink.Files) (batch : Inputs T.Object) : Prop where
  reads : Reads disk .caller
  opened : expand f disk (r.settings g) paths = some batch
  files : r.objects pop = batch.map Raw.object
  kept : Retained (fun u => (v.file u).sections.val.length) batch
  slice : v.slice (r.objects pop) = some xs
  rows : xs.val = (r.objects pop).map v.file
  icf : (v.context (r.settings g)).icf = DriverRouteEvidence.Witness.j1.finish.icf.isSome

variable {xs : Batch σ}

theorem positiveClass (h : Handoff v r f g pop xs disk batch)
    (d : T.Dropped) (discarded : Mask) (mask : discarded = v.masks d) :
    (table v t).classify (r.settings g) (r.objects pop) d = some none ∧
    observe (v.context (r.settings g)) xs discarded = some none ∧
    let c := v.context (r.settings g)
    classify_all c.par c.storage xs discarded c.debug c.scripts c.naming
      (force c.icf (xs.val.map headers)) = ok (.Ok none) := by
  have lengths : xs.val.map (fun o => o.sections.val.length) = [8,6] := by
    erw [h.rows,List.map_map]
    exact sizes h.reads h.opened h.files h.kept
  obtain ⟨raw,answer⟩ := serialReturn _ xs discarded (h.icf.trans DriverEarlyClassify.icfOff) lengths
  refine ⟨?_,answer,raw⟩
  change (v.slice (r.objects pop)).bind _ = _
  rw [h.slice,← mask]
  exact answer

/-- Supply Prepared and the native classify gate at exactly the population
of DriverScopeJoin.Execution. The native relation is to the translated
operation with its actual arguments, before evaluating the result. -/
theorem positivePrep (h : Handoff v r f g pop xs disk batch)
    (sh : T.Shards) (d : T.Dropped) (discarded : Mask)
    (mask : discarded = v.masks d)
    (native : (r.classify pop).toOption = observe (v.context (r.settings g)) xs discarded)
    (globals : t.globals (r.settings g) (r.objects pop) = some sh)
    (comdat : t.comdat (r.settings g) (r.objects pop) = some d)
    (off : t.collects (r.settings g) = false)
    (ordinary : t.overlaps (r.settings g) (r.objects pop)
      (t.winners (r.settings g) (r.objects pop) d sh) = false) :
    ∃ p : DriverProductionObserve.Prepared (calls f (table v t)) (r.settings g) (r.objects pop),
      p.shards = sh ∧ p.dropped = d ∧ p.classes = none ∧
      r.classify pop = .ok p.classes ∧
      (r.classify pop).toOption = (table v t).classify (r.settings g) (r.objects pop) p.dropped := by
  obtain ⟨classified,answer,_⟩ := positiveClass v t r f g pop h d discarded mask
  have returned := native.trans answer
  refine ⟨⟨sh,d,none,globals,comdat,classified,off,ordinary⟩,rfl,rfl,rfl,?_,
    returned.trans classified.symm⟩
  cases h : r.classify pop with
  | error => rw [h] at returned; cases returned
  | ok a =>
    rw [h] at returned
    exact congrArg Except.ok (Option.some.inj returned)

#print axioms serialReturn
#print axioms positiveClass
#print axioms positivePrep
end LinkReference.Equivalence.DriverClassPrep
