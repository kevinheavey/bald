import DriverRegularKeep
import DriverHomePairSelection
import DriverAuditExcused
import DriverLivePcWitness

/-! Exercise the computed masks on the two-file positive GNU case.
The independent strong-definition table supplies homes for the selection
checker. This is a prefix model, with no claim about a Rust execution. -/
namespace LinkReference.Equivalence.DriverRegularKeep.Pair
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (a files program bfd places inputs fate)
open DriverRouteEvidence.Witness (args o1 j1 src)
open DriverTwicePair (walk rows clean)
open SystemExample (b)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

noncomputable def stages := calls o1 true

noncomputable def pair : Run :=
  ⟨o1,[a,b],walk o1.multiple (rows [a,b]),kept (compete {} [a,b])⟩

theorem parsed : LinkRoutes.Ideal.objects stages files args = some [a,b] :=
  DriverTwicePair.Model.pc_parsed

theorem opened :
    (System.opened j1 : CoreLink.Snapshot _).run files = .ok (src,o1,pair.files.map Input.object) ∧
    System.informed j1 o1 inputs = .ok o1 ∧ o1.gc = false := by
  refine ⟨?_,DriverPositiveExample.PC.informs,by kernel_rfl⟩
  have h := DriverPositiveExample.PC.opens
  rw [LinkEvaluate.go_is] at h
  exact h

private theorem clear : clean (rows [a,b]) (walk o1.multiple (rows [a,b])) = true := by
  rw [DriverTwicePair.Model.callerRows]
  kernel_rfl

theorem run : (driven stages).select files args = some pair :=
  selectedRun (o := o1) (strip := true) (paths := ["a.o","b.o"])
    (fs := files) (us := [a,b]) parsed opened.2.2 clear

theorem live : LinkRoutes.Ideal.live stages files args = some pair.live :=
  (LinkRoutes.known run).2.2.2

/-- Replacing the caller with another copy of the provider stops the
same no-GC route at binding, before it can return any live mask. -/
theorem collision :
    LinkRoutes.Ideal.live stages DriverGnuDomain.Clash.files args = none := by
  have eq := (route (o := o1) (strip := true) (paths := ["a.o","b.o"])
    (fs := DriverGnuDomain.Clash.files) (us := [DriverGnuDomain.Clash.a,b])
    (DriverTwicePair.Model.parsed o1.multiple) opened.2.2).2
  rw [DriverTwicePair.observed,DriverTwicePair.ordinary.2.2.2.2] at eq
  exact eq

theorem exactPair : Exact pair program :=
  selection (o := o1) (strip := true) (paths := ["a.o","b.o"]) (fs := files)
    (named := System.named inputs fate.link) DriverGnuDomain.pc run DriverNoGrowPair.choice
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) opened.2.2

noncomputable def base : Chosen := {homes := DriverHomePair.binding.homes}

/-- Resolve the six comparisons with the report generated from the
route. In particular there is no explicit set of kept rows in base. -/
theorem fits : (observed pair base).Fits program := by
  let c := observed pair base
  have static : program.options.static = true := by kernel_rfl
  have exports : c.misexported program = [] := by
    simp [Chosen.misexported,exported,exportable,exportedFor,static,show c.exports = {} from rfl]
  have defs : (c.moved program).isEmpty = true := by
    have h := DriverHomePair.passes c rfl
    exact congrArg Prod.snd (Option.some.inj h)
  have lost : c.lost program = [] := (exactPair.retention base).1
  have files : c.files = DriverHomePair.report.files := congrArg Array.toList DriverHomePair.pairUnits
  have same : c.sameFiles program = true := by
    rw [Chosen.sameFiles,files]
    exact DriverHomePair.fits _ (List.Mem.head _)
  have all : (c.conditions program).all Prod.snd = true := by
    rw [Chosen.conditions,defs,exports,lost,same]
    rfl
  exact List.all_eq_true.mp all

noncomputable def meaning : Meanings Run _root_.Unit (_root_.Unit × _root_.Unit) where
  invocation := DriverGnuDomain.inv
  on disk argv := disk = files ∧ argv = args
  knows x p k := p.link.source.files = x.files.toArray ∧
    (observed x base).Fits p ∧ (observed x base).Within p ∧
    k = mask x
  slots _ := {}
  changes _ := DriverNoSlotPC.unchanged
  places _ _ := places

theorem chose : Chose meaning files args program [] (mask pair) pair := by
  obtain ⟨_,within,_,same⟩ := exactPair.retention base
  refine ⟨⟨⟨rfl,rfl⟩,bfd.1,?_⟩,rfl,?_⟩
  · change (referenceFor DriverGnuDomain.inv files args).isSome = true
    rw [bfd.2.1]
    rfl
  · rw [same]
    exact ⟨exactPair.files,fits,within,rfl⟩

theorem claim : SelectClaim (driven stages) meaning := by
  constructor
  · rintro fs argv p x ⟨⟨rfl,rfl⟩,ask,_⟩ ok
    rw [DriverAuditExcused.uniqueSelection ask bfd.1,Option.some.inj (ok.symm.trans run)]
    exact ⟨_,_,chose⟩
  · rintro fs argv p ⟨⟨rfl,rfl⟩,_,_⟩
    left
    rw [run]
    rfl

/-- Recover the mask even for arbitrary witnesses of SelectClaim.sound.
The knowledge relation does not assert equality with reference sections. -/
theorem witnesses {x : Run} {extra : List Section} {k : Section → Bool}
    (ok : (driven stages).select files args = some x)
    (h : Chose meaning files args program extra k x) :
    extra = [] ∧ (∀ s, k s = true ↔ s ∈ program.sections) ∧
      ∀ f n, Live.candidate program.link.source f n = true →
        k (f,n) = (observed x base).keeps program (f,n) := by
  have empty := Selection.allows_nil h.allowed exactPair.selected.off
  obtain rfl := Option.some.inj (ok.symm.trans run)
  obtain ⟨_,_,_,rfl⟩ := h.knows
  exact ⟨empty,exactPair.sections,exactPair.agrees base⟩

theorem positions (s : Section) :
    mask pair s = true ↔ s ∈ [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by
  obtain ⟨f,n⟩ := s
  have raw := exactPair.raw f n
  have files := DriverNoGrowPair.objects
  change (pair.live f n && (DriverNoGrowPair.allocated #[a,b]).contains (f,n)) = true ↔ _
  rw [Bool.and_eq_true,List.contains_iff_mem,raw,← DriverNoGrowPair.positions,← files,
    DriverNoGrowPair.mem_allocated]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

/-- The sole original PC32 use has a live caller and live destination.
Its RELA header has a raw bit but no allocated contribution. -/
theorem controls :
    ¬ Excused program ∧ mask pair (0,1) = true ∧ mask pair (1,1) = true ∧
    pair.live 0 2 = true ∧ mask pair (0,2) = false ∧ pair.live 2 1 = false ∧
    (observed pair base).uses program = [(0,DriverHomePair.pc32)] ∧
    program.link.place (program.link.key 0 2) = .inside 1 1 0 ∧
    Slots.Enough (program.grown []) {} DriverNoSlotPC.unchanged (mask pair) := by
  have caller : mask pair (0,1) = true := (positions _).mpr (by decide)
  have target : mask pair (1,1) = true := (positions _).mpr (by decide)
  refine ⟨bfd.2.2,caller,target,?_,?_,?_,?_,
    DriverPositiveExample.PC.crossFile.2.1,?_⟩
  · apply (exactPair.raw 0 2).mpr
    rw [Live.Place,DriverNoGrowPair.objects]
    decide +kernel
  · exact Bool.eq_false_iff.mpr fun yes => (by decide : (0,2) ∉
      ([(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] : List Section)) ((positions _).mp yes)
  · apply Bool.eq_false_iff.mpr
    intro live
    have lt := ((exactPair.raw 2 1).mp live).1
    rw [DriverNoGrowPair.objects] at lt
    exact (by decide : ¬ 2 < 2) lt
  · have source := (exactPair.rows base 0 1 (by decide +kernel)).mpr
      ((exactPair.sections _).mp caller)
    rw [DriverHomePair.uses,ite_eq_left source]
  · intro atom mem _ i hi
    have row := DriverLivePcWitness.onlyUse mem (Array.getElem?_eq_getElem hi)
    simp only [Prod.mk.injEq] at row
    obtain ⟨file,_,_,reloc⟩ := row
    apply DriverNoSlotPC.serves {} (by kernel_rfl)
    rw [DriverNoSlotPC.direct]
    simp only [getElem!_pos (Slots.source (program.grown []) atom).relocs i hi,reloc,file]
    kernel_rfl

#print axioms opened
#print axioms live
#print axioms run
#print axioms collision
#print axioms exactPair
#print axioms fits
#print axioms claim
#print axioms witnesses
#print axioms positions
#print axioms controls
end LinkReference.Equivalence.DriverRegularKeep.Pair
