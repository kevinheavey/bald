import DriverSlotPairFlags
import DriverRouteReadyControls

/-! Use the byte-preserving route model to exercise the driver bridge.
Its layout, binding and slot token are still model observations. -/
namespace LinkReference.Equivalence.DriverSlotPair.Controls
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (program files first bfd)
open DriverPCNumber.Examples (chosen allRows pc32 code)
open DriverRouteEvidence.Witness (args)
open DriverRouteReady.Controls (input types model selected)
open DriverLastHint.Examples (setting base report)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

private def work : List (List (List Row)) := [[[],[(0,1,0,pc32)]],[[]]]

private theorem complete : work.flatten.flatten = DriverPCNumber.numbered chosen := by
  rw [allRows]
  rfl

/-- Exercise the GOT shortcut even with relaxation and wide symbols.
With one GOTPCREL site the same assignment takes the slow path. -/
private def layout (bits : List Bool) (addr : Nat) : DriverLastHint.Report :=
  {report 1 addr with
    wideSymbols := true
    noRelaxableAddresses := DriverRouteEvidence.noRelaxable bits}

private def calls : LinkRoutes.Calls types.types :=
  {model 1 with next := fun q _ _ _ addr =>
    DriverLastHint.retry q (layout (flags work) addr) id (some (0 : Nat))}

private noncomputable def observed :=
  {DriverRouteReady.Controls.meaning with
    knows := fun x p k => x = input ∧ DriverRouteReady.Controls.meaning.knows x p k
    changes := fun _ s n => s == (0,1) && n == 0}

private theorem choice : Chose observed files args program [] (fun _ => true) input := by
  refine ⟨DriverRouteReady.Controls.linked,rfl,rfl,?_,rfl,rfl⟩
  change input.files = program.link.source.files.toList.map (·.bytes)
  rw [DriverPositiveExample.PC.selected,DriverPositiveExample.PC.one_is,LinkShared.Run.two_is]
  rfl

private theorem placed {p extra kept} (h : Chose observed files args p extra kept input) :
    ∃ t f, Ready (driven calls) observed files args p extra kept input t (calls.sections f,base+8) := by
  let policy : DriverLastHint.Policy calls input :=
    ⟨setting,layout (flags work),fun _ => id,fun _ => some (0 : Nat),fun _ => rfl⟩
  have ordinary := DriverLastHint.Examples.ordinary
  exact firstReady rfl h rfl policy (a := base+8) rfl (work := work)
    (by rw [complete]; exact List.Subset.refl _) rfl rfl rfl rfl rfl ordinary.low ordinary.fits

theorem claim : ScanClaim (driven calls) observed := by
  constructor
  · intro fs argv p extra kept x t h _
    obtain ⟨rfl,rfl⟩ := h.linked.1
    exact sound rfl h t
  · intro fs argv p extra kept x h
    obtain ⟨rfl,rfl⟩ := h.linked.1
    have eq : x = input := h.knows.1
    subst x
    obtain ⟨t,_,run⟩ := placed h
    exact .inl (Option.isSome_iff_exists.mpr ⟨t,run.scanned⟩)

theorem exercised :
    (driven calls).select files args = some input ∧ input.files = [first,LinkShared.second] ∧
    ¬ Excused program ∧ flags work = [false,false] ∧
    observed.changes input (0,1) 0 = true ∧
    ∃ t, (driven calls).scan input = some t ∧ observed.slots t = {} ∧
      Slots.Enough (program.grown []) {} (observed.changes input) (fun _ => true) := by
  obtain ⟨t,_,run⟩ := placed choice
  have same : (driven calls).select = LinkRoutes.Stage.inputs (model 1) := by rfl
  rw [same]
  exact ⟨selected,rfl,bfd.2.2,rfl,rfl,t,run.scanned,rfl,claim.sound _ _ _ _ _ _ t choice run.scanned⟩

/-- Change the same relocation in both views: Plan.scan visits atom
data, whereas Slots.source can look through it to the original object. -/
private def other := {pc32 with code := 9}

private noncomputable def indirect : Selection :=
  let d := {code with relocs := #[other]}
  let l := program.link
  let src := l.source
  let fs := src.files.modify 0 fun f => {f with sections := f.sections.set! 1 d}
  {program with
    atoms := program.atoms.set! 0 ⟨0,d⟩,
    link := {l with source := {src with files := fs}}}

theorem needsWord :
    (Plan.scan indirect.options indirect.link indirect.atoms).map (·.words) = .ok 1 ∧
    ¬ Slots.Enough indirect {} (observed.changes input) (fun _ => true) ∧
    DriverLastHint.fast setting (layout (flags [[[],[(0,1,0,other)]],[[]]]) (base+8)) = false := by
  refine ⟨?_,?_,by kernel_rfl⟩
  · simp only [indirect,code,DriverPCNumber.Examples.src,chosen,DriverPositiveExample.PC.program_is]
    cbv
  intro ok
  have mem : indirect.atoms[0]? = some ⟨0,{code with relocs := #[other]}⟩ := by kernel_rfl
  have row := ok _ (Array.mem_of_getElem? mem) rfl 0 (by decide +kernel)
  have bad : Slots.serves indirect {} (observed.changes input)
      ⟨0,{code with relocs := #[other]}⟩ 0 = false := by
    simp only [Slots.serves,Slots.addressed,Slots.stands,
      Std.HashSet.contains_empty,Std.HashMap.getElem?_empty]
    kernel_rfl
  exact Bool.noConfusion (bad.symm.trans row)

#print axioms claim
#print axioms exercised
#print axioms needsWord
end LinkReference.Equivalence.DriverSlotPair.Controls
