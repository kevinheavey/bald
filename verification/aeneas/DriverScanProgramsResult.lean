import DriverScanProgramsContext
import DriverScanProgramsSchedule

/-! The jobs used to read the sections, scan each file, and merge the
finished tables are identical. The result includes the conversion and
context calls, not just existence of some schedule. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverScanSeeds DriverProductionSlots
open SystemLink SystemLink.Meaning SystemLink.Stages
attribute [local instance high] scannerView

variable {σ : Type} [Foreign σ] [Calls σ]

structure Prepared (p : BaldStage.Program σ) (s : Plan σ) : Prop where
  columns : Columns p s
  size : s.flags.val.length = p.binding.globals.length
  scheduled : Scheduled p (jobs p s) s.flags false

variable {p : BaldStage.Program σ} {s : Plan σ}

theorem Prepared.contextAt (h : Prepared p s) (i : Std.Usize) (lt : i.val < p.files.length) :
    let j := jobs p s i.val
    bald_resolve_walk.bald_input_types.FileId.from_usize_unchecked i = ok j.file ∧
    newContext (context j).common j.file j.obj = ok (context j) ∧
    (context j).has_ifuncs = false ∧ (context j).shared = false ∧
    (context j).global_flags = s.flags ∧
    (context j).globals.val.length = j.obj.symbols.val.length - j.obj.first_global.val := by
  have stat := (h.scheduled.direct i.val lt).static
  refine ⟨fileId h.columns i lt,constructed h.columns i.val lt,?_,rfl,rfl,
    (indexed h.columns i.val lt).2.2.2.2.2⟩
  exact List.any_eq_false.mpr fun f m => by simp [stat.ordinary f m]

/-- The scan and merge result at every compatible layout and selection. -/
def Produces (p : BaldStage.Program σ) (s : Plan σ) : Prop :=
  ∀ {τ : Type} [bald_layout_ifunc_aliases.Foreign τ]
    [bald_layout_ifunc_aliases.ForeignCalls τ]
    (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (_same : files.val.map (fun f => BaldStage.bytesOf f.data) =
      p.files.map (fun u => BaldStage.bytesOf u.file.data))
    (res : bald_layout_ifunc_aliases.bald_resolve_types.Resolution (σ := τ))
    {T : Type} (inst : core.ops.function.Fn T Std.U32 Bool) (imported : T)
    (sel : Selection) (_domain : DriverSlotTransport.Slice sel)
    (_chosen : p.files.map (fun u => BaldStage.bytesOf u.file.data) =
      sel.link.source.files.toList.map (·.bytes)) (changes : Section → Nat → Bool),
    ∃ xs : Slice Scan, batch (jobs p s) p.files.length = some xs.val ∧
      xs.val.length = sel.link.source.files.size ∧
      (∀ i < p.files.length,
        p.files[i]?.map (·.file) = some (jobs p s i).obj ∧
        p.binding.files[i]? = some (jobs p s i).globals.val ∧
        xs.val[i]? = scanFile (jobs p s i)) ∧
      ∃ t, bald_layout_ifunc_aliases.got.merge_files inst initial xs
        (files,res,s.flags,noStubs) (.X86_64,false,false,true,false) imported = ok (.Ok (),t) ∧
        NoDemand xs.val t ∧ ({} : Slots).Enough sel changes (fun _ => true)

theorem Prepared.production (h : Prepared p s) : Produces p s := by
  intro τ _ _ files same res T inst imported sel domain chosen changes
  exact DriverProductionSlots.production p (jobs p s) s.flags false h.scheduled
    files same res inst imported sel domain chosen changes

#print axioms Prepared.contextAt
#print axioms Prepared.production
end LinkReference.Equivalence.DriverScanPrograms
