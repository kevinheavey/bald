import DriverNoDynamicInfoMachine
import DriverNoDynamicInfoControls
import DriverNoDynamicInfoExample
import DriverNoDynamicInfoLink
import DriverAddressPassSettings

/-! The GNU raw command result is DriverNoDynamicInfo.gnu. This additional
entry point accepts DriverAddressPass.Command and therefore allows the
norelro command used for the ordinary segment proof. Use the same selection
and command loading policy as the link. Supply all ordinary scan ranges in
occurrence order. The output is the normal MIR projection of the option,
with the two other writer tests left open. -/
open Aeneas Aeneas.Std bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Scan.Static SystemLink.Meaning
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem addressPass {σ : Type} [Foreign σ] [Calls σ]
    {p : Selection} {explicit ns} (cmd : DriverAddressPass.Command p explicit ns)
    (j : Command.Job) (libs : p.link.source.libraries = #[])
    (exports : j.loading.exportDynamic = false) (lists : j.loading.lists = [])
    (rs : List (Ranges σ)) (rows : ∀ r ∈ rs, eligible r) :
    imageFlags p.options.kind = some (false,false) ∧
    ∃ ds, List.Forall₂ ran rs ds ∧ Silent ds ∧
      ∀ (binding : α → Bool) supplied empty keep,
        projected p j ds binding supplied empty keep = some none ∧
        ∀ iplt interp, dynamicGuard (projected p j ds binding supplied empty keep) iplt interp =
          some (iplt || interp) := by
  refine ⟨?_,compose rs rows p j (ordinary p j cmd.kind libs exports lists)⟩
  rw [classification,cmd.kind]
  rfl

open DriverAddressPass.Sample (settings job)

theorem addressCommand :
    DriverAddressPass.Command DriverAddressPass.Sample.selected (some false) [.Missing,.Missing] :=
  ⟨settings.1,settings.2.1,settings.2.2.1,settings.2.2.2,by scalar_tac,by simp,by simp,by simp⟩

/-- The command side is inhabited, independently of the proof obligations
for the object readers and layout. -/
theorem addressExample (supplied empty : Bool) (keep : List (String × Bool) → Bool) :
    let p := DriverAddressPass.Sample.selected
    layoutInfo (fast (switches p.options.kind job.loading supplied empty keep)
      p.link.source.libraries.size false false) = some none := by
  obtain ⟨_,libs,_,exports,lists⟩ := norelro
  exact (congrArg layoutInfo (ordinary _ job addressCommand.kind libs exports lists
    supplied empty keep)).trans projection

#print axioms addressPass
#print axioms addressCommand
#print axioms addressExample
end LinkReference.Equivalence.DriverNoDynamicInfo
