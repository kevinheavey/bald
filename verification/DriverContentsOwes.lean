import DriverCopyGapsExamples
import DriverFeaturePairExample
import DriverProtectPair
import DriverLatePair
import DriverNoGotAliasExamples

/-! Contents for the fixed GNU PC32 replay. The fixture supplies the image and
layout. The byte stores below are model stores, not a translation of the Rust
writer. No verdict for the whole file or for another stage is needed. -/
namespace LinkReference.Equivalence.DriverContentsOwes
open SystemLink.Meaning DriverPositiveExample.PC
open DriverStaticOpenFinish (disabled OutputOwes)
open DriverStaticOpenFinish.Example (calls meaning run ready written)
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Use the copy and patch replay for the first contribution. Check the
remaining contributions separately, including both writable bytes. -/
theorem sections : case.sections = true := by
  have rest : (case.present.all fun (i,a) =>
      (i,a) == (0,0x401000) || !Case.whole (case.data i) || case.holds i a) = true := by
    decide_cbv
  apply List.all_eq_true.mpr
  rintro ⟨i,a⟩ mem
  have hit := List.all_eq_true.mp rest (i,a) mem
  simp only [Bool.or_eq_true,beq_iff_eq] at hit
  simp only [Bool.or_eq_true]
  rcases hit with (eq | skip) | held
  · cases eq
    exact .inr DriverCopyGaps.Examples.stored.2
  · exact .inl skip
  · exact .inr held

/-- The empty startup interval rules out loader rows. Direct references
exclude GOT aliases. The feature mask and permissions come from the
selected objects and the program headers of this very write. -/
theorem delivers : Delivers .contents DriverLatePair.output := by
  obtain ⟨a,bounds⟩ := DriverLatePair.empty
  refine DriverOwesJoin.Contents.delivers ?_ DriverLatePair.read bounds
  refine DriverNoGotAlias.contents DriverLatePair.read bounds ?_ ?_
    DriverLatePair.routines.right ?_ ?_ DriverLatePair.resolvers ?_
  all_goals rw [show DriverLatePair.output = case from case_is]
  · exact DriverNoGotAlias.Examples.direct
  · exact sections
  · decide_cbv
  · exact DriverFeaturePair.processor.2
  · exact protection.1

/-- Identify the arbitrary successful write and open in Owes by determinism.
Readiness fixes the grown selection and scan, even for an arbitrary extra list. -/
theorem owes : Owes (driven (disabled calls)) meaning .contents := by
  intro _ _ p extra _ x t l b f r made _ read
  obtain ⟨rfl,grown,_⟩ := r.chose.knows
  have scan : run = t := Option.some.inj r.scanned
  have eq := Option.some.inj (made.symm.trans (written t l))
  rw [eq] at read
  subst t
  change File.open file places.startup = .ok f at read
  have same := Except.ok.inj (read.symm.trans DriverFeaturePair.read)
  subst f
  change Delivers .contents ⟨p.grown extra,places,opened⟩
  rw [grown]
  exact delivers

theorem outputOwes
    (layout : Owes (driven (disabled calls)) meaning .layout)
    (tables : Owes (driven (disabled calls)) meaning .tables)
    (unwind : Owes (driven (disabled calls)) meaning .unwinding)
    (traces : Owes (driven (disabled calls)) meaning .traces) :
    OutputOwes (disabled calls) meaning :=
  fun stage _ _ => DriverOwesJoin.owes layout tables owes unwind traces stage

/-- Exercise the quantified obligation on the raw ld.bfd command. -/
theorem live :
    DriverGnuDomain.Domain files args ∧ ¬ Excused program ∧
    Ready (driven (disabled calls)) meaning files args program []
      (fun _ => true) (DriverWitness.programOf run) run ((),()) ∧
    (driven (disabled calls)).write (DriverWitness.programOf run) run ((),()) = some file ∧
    File.open file places.startup = .ok opened ∧
    case.number 0x401003 4 = some 1 ∧ case.leads 0x401003 = some 0x401008 ∧
    Delivers .contents DriverLatePair.output :=
  ⟨DriverGnuDomain.pc,bfd.2.2,ready,written _ _,DriverFeaturePair.read,
    code.2.2.1,code.2.2.2.1,
    owes _ _ _ _ _ _ _ _ _ _ ready (written _ _) rfl DriverFeaturePair.read⟩

/-- Clearing the displacement still permits an open and preserves every
copy gap. The contents owner must nevertheless reject this file. -/
theorem unpatched :
    ∃ f, File.open (file.set! 4099 0) places.startup = .ok f ∧
      ¬ Delivers .contents {case with file := f} := by
  have bad := DriverCopyGaps.Examples.mutations.1
  change (match File.open (file.set! 4099 0) places.startup with
    | .error _ => none
    | .ok f =>
      let c := {case with file := f}
      some (c.copies (c.data 0) 4096 [(3,4)],c.holds 0 0x401000)) = some (true,false) at bad
  split at bad
  · contradiction
  · rename_i f read
    refine ⟨f,read,?_⟩
    intro right
    let c := {case with file := f}
    have good : c.sections = true := right ("sections",c.sections)
      (by simp [Case.conditions,c]) (by change owner "sections" = .contents; decide)
    have here : (0,0x401000) ∈ case.present := by decide_cbv
    have whole : Case.whole (case.data 0) = true := by decide_cbv
    have held : (!Case.whole (case.data 0) || c.holds 0 0x401000) = true :=
      List.all_eq_true.mp good (0,0x401000) here
    have wrong : c.holds 0 0x401000 = false := congrArg Prod.snd (Option.some.inj bad)
    simp [whole,wrong] at held

#print axioms unpatched
#print axioms owes
#print axioms live
end LinkReference.Equivalence.DriverContentsOwes
