import DriverLayoutOwes
import DriverContentsOwes
import DriverTablesOwes
import DriverTraceOwesPair
import DriverPositiveExampleControls

/-! One disabled ld.bfd replay. The calls fix the input run, including
the reference placement and image. The owner proofs check that model's
stores and observations. There is no correspondence claim for Rust. -/
namespace LinkReference.Equivalence.DriverOwesUnified
open SystemLink.Meaning DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled OutputOwes)
open DriverStaticOpenFinish.Example (calls meaning run ready written staticWrite)
open DriverWitness (programOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Unwinding needs no agreement with the model writer, scan or places.
The raw command determines the selection. Its allowed growth introduces
no frames, and this invocation leaves frame lookup disabled. -/
theorem unwinding {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (gnu : m.invocation = .driver "ld.bfd")
    (domain : ∀ fs argv, m.on fs argv → fs = files ∧ argv = args) :
    Owes s m .unwinding := by
  intro fs argv p extra kept x t l b f r _ _ _
  obtain ⟨on,ask,_⟩ := r.chose.linked
  obtain ⟨rfl,rfl⟩ := domain fs argv on
  rw [gnu] at ask
  have same := DriverAuditExcused.uniqueSelection ask bfd.1
  subst p
  exact DriverFramesPair.Example.anyOutput r.chose.allowed _ _

/-- Layout, contents and tables identify the model write. The trace
proof uses its startup bounds and absence of an SFrame header. -/
theorem output : OutputOwes (disabled calls) meaning :=
  DriverContentsOwes.outputOwes DriverLayoutOwes.owes DriverTablesOwes.owes
    (unwinding rfl (fun _ _ on => on)) DriverTraceOwes.Pair.replayOwes

/-- Selection and scan have actual obligations even though they own no
final conditions. Selection uniqueness fixes the requested program. The
model fixes the grown program and scan even for other allowed extras. -/
theorem correct : Correct (driven (disabled calls)) meaning where
  select := {
    sound := by
      intro fs argv p x linked chosen
      obtain ⟨⟨rfl,rfl⟩,ask,_⟩ := linked
      have same := DriverAuditExcused.uniqueSelection ask bfd.1
      have selected : programOf run = x := Option.some.inj chosen
      subst p x
      exact ⟨[],fun _ => true,ready.chose⟩
    complete := by
      intro fs argv p linked
      obtain ⟨rfl,rfl⟩ := linked.1
      exact .inl rfl }
  scan := {
    sound := by
      intro fs argv p extra kept x t chose scanned
      obtain ⟨rfl,grown,rfl⟩ := chose.knows
      have same : run = t := Option.some.inj scanned
      subst t
      rw [grown]
      exact ready.enough
    complete := fun _ _ _ _ _ _ _ => .inl rfl }
  refuses := by
    rintro _ _ ⟨rfl,rfl⟩ clash
    have impossible := (reference_clashes_for clash).symm.trans bfd.2.1
    contradiction
  owes := DriverStaticOpenFinish.allStages output
  limits := fun _ _ _ _ _ _ _ _ _ _ ready written _ opened =>
    SystemLink.Meaning.Case.bounded_started opened (staticWrite.started ready written)
  completes := {
    place := fun _ _ _ _ _ _ _ _ _ => .inl rfl
    write := by
      intro fs argv p extra kept x t l r
      obtain rfl := r.chose.knows.1
      exact .inl (by rw [written]; rfl)
    opens := DriverOpenStatic.opens staticWrite.extent staticWrite.headers
    finish := driver_finish (DriverIdentifyCall.disabled calls meaning) }

/-- This domain is exactly the PC32 snapshot and argv. Refusal is
vacuous there because the reference succeeds on that one command. -/
theorem singleton :
    SystemEquivalentIfFor (.driver "ld.bfd") (fun fs argv => fs = files ∧ argv = args)
      (LinkRoutes.Stage.link (disabled calls)) := by
  have same : (driven (disabled calls)).link = LinkRoutes.Stage.link (disabled calls) :=
    funext fun fs => funext fun argv => driven_link _ fs argv
  rw [← same]
  exact join correct

/-- Observe the live input row, the field's LOAD mapping and the target
in the second object on the very case delivered through finish. -/
theorem command :
    DriverGnuDomain.Domain files args ∧
    AsksSystemFor (.driver "ld.bfd") files args program ∧ ¬ Excused program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧
    Ready (driven (disabled calls)) meaning files args program []
      (fun _ => true) (programOf run) run ((),()) ∧
    (driven (disabled calls)).write (programOf run) run ((),()) = some own ∧
    (driven (disabled calls)).finish (programOf run) ((),()) own = some own ∧
    LinkRoutes.Stage.link (disabled calls) files args = some own ∧ Shows program own ∧
    File.open own places.startup = .ok opened ∧ opened.bytes = own ∧
    (∀ stage, Delivers stage DriverLatePair.output) ∧
    DriverLatePair.output.options.static = true ∧ DriverLatePair.output.view.entries = [] ∧
    (program.atoms.toList.flatMap fun a => a.data.relocs.toList.map fun r =>
      (a.file,a.data.index,r.offset,r.code,r.symbol,r.addend)) = [(0,1,3,2,2,-4)] ∧
    program.link.place (program.link.key 0 2) = .inside 1 1 0 ∧
    Relr.Elf.number first 67 4 = 0 ∧ Relr.Elf.number own 4099 4 = 1 ∧
    DriverLatePair.output.near 0x401003 4 = some 4099 ∧
    DriverLatePair.output.leads 0x401003 = DriverLatePair.output.home (1,1) 0 ∧
    DriverLatePair.output.home (1,1) 0 = some 0x401008 := by
  have made := written run ((),())
  rw [file_is] at made
  obtain ⟨finished,⟨f,read,bytes,all⟩,right⟩ :=
    DriverStaticOpenFinish.shows staticWrite (DriverIdentifyCall.disabled calls meaning)
      output ready made
  have same : f = opened := Except.ok.inj (read.symm.trans opens_own)
  subst f
  have linked := (DriverStaticOpenFinish.link staticWrite output rfl ready made).1
  have field := LoadPair.displacement.2.1
  rw [file_is] at field
  refine ⟨DriverGnuDomain.pc,bfd.1,bfd.2.2,bfd.2.1,ready,made,finished,linked,right,
    read,bytes,all,DriverLatePair.facts.static,DriverLatePair.startup.2.2,
    crossFile.1,crossFile.2.1,patched.1,field,?_⟩
  rw [show DriverLatePair.output = case from case_is]
  exact ⟨LoadPair.displacement.1,code.2.2.2.1.trans code.2.1.symm,code.2.1⟩

/-- Clearing the displacement still opens and satisfies unwinding at
the same places, but defeats the joined guarantee through contents. -/
theorem cleared :
    ∃ f, File.open (own.set! 4099 0) places.startup = .ok f ∧
      Delivers .unwinding ⟨program.grown [],places,f⟩ ∧
      ¬ Delivers .contents ⟨program.grown [],places,f⟩ := by
  rw [← file_is]
  obtain ⟨f,read,bad⟩ := DriverContentsOwes.unpatched
  refine ⟨f,read,DriverFramesPair.Example.anyOutput rfl _ _,?_⟩
  rw [← case_is] at bad
  exact bad

#print axioms cleared
#print axioms unwinding
#print axioms output
#print axioms correct
#print axioms singleton
#print axioms command
end LinkReference.Equivalence.DriverOwesUnified
