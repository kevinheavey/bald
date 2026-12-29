import DriverGotFallback
import DriverProductionSlots

/-! Close the dispatch and initialization gap for the scheduled static scan.
Keep the byte, selection and reader contracts of DriverProductionSlots. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverGotFallback
open DriverProductionSlots SystemLink SystemLink.Meaning SystemLink.Stages

variable {σ : Type} [Foreign σ] [Calls σ]
    {τ : Type} [bald_layout_ifunc_aliases.Foreign τ] [bald_layout_ifunc_aliases.ForeignCalls τ]

theorem scheduled (p : BaldStage.Program σ) (jobs : Jobs σ)
    (flags : Slice Std.U8) (lld parallel hasIfuncs : Bool) (schedule : Scheduled p jobs flags lld)
    (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (same : files.val.map (fun f => BaldStage.bytesOf f.data) =
      p.files.map (fun u => BaldStage.bytesOf u.file.data))
    (o : bald_layout_ifunc_aliases.origins.Origins (σ := τ))
    {T : Type} (inst : core.ops.function.Fn T Std.U32 Bool) (imported : T)
    (sel : Selection) (domain : DriverSlotTransport.Slice sel)
    (chosen : p.files.map (fun u => BaldStage.bytesOf u.file.data) =
      sel.link.source.files.toList.map (·.bytes)) (changes : Section → Nat → Bool) :
    ∃ xs : Slice Scan, batch jobs p.files.length = some xs.val ∧
      xs.val.length = sel.link.source.files.size ∧
      (∀ i < p.files.length,
        p.files[i]?.map (·.file) = some (jobs i).obj ∧
        p.binding.files[i]? = some (jobs i).globals.val ∧
        xs.val[i]? = scanFile (jobs i)) ∧
      collect inst imported files o flags lld parallel hasIfuncs xs = some (ok (.Ok (),initial)) ∧
      NoDemand xs.val initial ∧ ({} : Slots).Enough sel changes (fun _ => true) := by
  obtain ⟨xs,ran,n,ordered,_,_,h,enough⟩ :=
    production p jobs flags lld schedule files same o.resolution inst imported sel domain chosen changes
  obtain ⟨merged,empty⟩ := quietFiles inst imported files o flags lld parallel hasIfuncs xs h.files
  exact ⟨xs,ran,n,ordered,merged,empty,enough⟩

#print axioms scheduled
end LinkReference.Equivalence.DriverGotFallback
