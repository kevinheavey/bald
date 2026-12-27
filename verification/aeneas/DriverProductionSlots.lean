import DriverScanSeedsSections
import DriverProductionSlotsMerge
import ScanHeard
import BaldStages
import DriverSlotTransport

/-! One complete placement range per file, in Program order. This joins
the translated callees of scan_file_in and layout, without modeling the
scheduler, the dispatch to these calls or construction of the readers. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverProductionSlots
open DriverScanSeeds bald_layout_placement
open SystemLink SystemLink.Meaning SystemLink.Stages

theorem finish_fresh : finishFile fresh = ok quiet := by
  simp [finishFile,finish.project,layout.project,fresh,quiet,copyVec,
    _root_.bald_reloc_scan_loop.demands.Demands.finish,
    _root_.bald_reloc_scan_loop.bald_reloc_scan.ScanResult.deduped,
    _root_.bald_reloc_scan_loop.bald_reloc_scan.dedup]

variable {σ : Type} [Foreign σ] [Calls σ]

def scanRange (p : Inputs σ) (range : core.ops.range.Range Std.Usize) := do
  let x ← start p
  let d ← seed x
  bald_reloc_scan_x86_64.bald_reloc_scan_loop.scan_sections
    (_root_.Scan.Static.target (σ := σ)) x (context p) p.places range d

/-- Use the scanner's own placement indices, including skipped sections. -/
def scanFile (p : Inputs σ) : Option Scan :=
  match (ScanTargets.indices p.places).match with
  | .ok range =>
    match (scanRange p range).match with
    | .ok (.Ok (),_,out) =>
      match (finishFile out).match with
      | .ok s => some s
      | _ => none
    | _ => none
  | _ => none

structure DirectFile (p : Inputs σ) : Prop where
  static : DriverScanSeeds.Static p
  sections : ∃ a b : Std.Usize, ScanTargets.indices p.places = ok ⟨a,b⟩ ∧ a.val ≤ b.val ∧
    ∀ i : Std.Usize, a.val ≤ i.val → i.val < b.val → Reads p i

theorem scanned {p : Inputs σ} (h : DirectFile p) : scanFile p = some quiet := by
  obtain ⟨a,b,indices,le,reads⟩ := h.sections
  obtain ⟨x,out,_,_,run,same,_⟩ :=
    no_needs p h.static a b _ indices ⟨le,Nat.le_refl _⟩ reads
  subst out
  have done_ : scanRange p ⟨a,b⟩ = ok (.Ok (),x,fresh) := run
  unfold scanFile
  rw [indices]
  simp only [Result.match.ok,done_,finish_fresh]

abbrev Jobs (σ : Type) [Foreign σ] := Nat → Inputs σ

def batch (jobs : Jobs σ) (n : Nat) := (List.range n).mapM fun i => scanFile (jobs i)

/-- Independent of the number of files. Preserve every file position,
even when the resulting GOT is empty. -/
theorem collected (jobs : Jobs σ) (n : Nat) (fits : n ≤ Std.Usize.max)
    (each : ∀ i < n, DirectFile (jobs i)) :
    ∃ xs : Slice Scan, batch jobs n = some xs.val ∧ xs.val.length = n ∧
      ∀ s ∈ xs.val, s = quiet := by
  obtain ⟨ys,run,related⟩ := _root_.Scan.Static.map_success
    (xs := List.range n) (run := fun i => scanFile (jobs i)) (good := fun _ s => s = quiet)
    (fun i m => ⟨quiet,scanned (each i (List.mem_range.mp m)),rfl⟩)
  have len : ys.length = n := related.length_eq.symm.trans List.length_range
  refine ⟨.from ys (len ▸ fits),?_⟩
  rw [Slice.from_val]
  refine ⟨run,len,?_⟩
  intro s mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (show s ∈ ys from mem)
  exact (List.forall₂_iff_get.mp related).2 i (by rw [List.length_range]; omega) hi

/-- The same ordered objects and symbol maps as the static stages. -/
structure Scheduled (p : BaldStage.Program σ) (jobs : Jobs σ)
    (flags : Slice Std.U8) (lld : Bool) : Prop where
  direct : ∀ i < p.files.length, DirectFile (jobs i)
  inputs : ∀ i < p.files.length,
    (jobs i).file.val = i ∧
    (jobs i).options.files.val = p.files.map (·.file) ∧
    (jobs i).common.resolution.globals.val = p.binding.globals ∧
    p.binding.files[i]? = some (jobs i).globals.val ∧
    (jobs i).common.global_flags = flags ∧ (jobs i).common.lld = lld

variable {τ : Type} [bald_layout_ifunc_aliases.Foreign τ]
  [bald_layout_ifunc_aliases.ForeignCalls τ]

/-- Layout and scan have separately extracted ObjectFile types. Compare
their backing bytes in order. The empty merge never reads the resolution
or calls the import test, so both are universally quantified. -/
theorem production (p : BaldStage.Program σ) (jobs : Jobs σ)
    (flags : Slice Std.U8) (lld : Bool) (schedule : Scheduled p jobs flags lld)
    (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (same : files.val.map (fun f => BaldStage.bytesOf f.data) =
      p.files.map (fun u => BaldStage.bytesOf u.file.data))
    (res : bald_layout_ifunc_aliases.bald_resolve_types.Resolution (σ := τ))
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
      ∃ t, bald_layout_ifunc_aliases.got.merge_files inst initial xs
        (files,res,flags,noStubs) (.X86_64,lld,false,true,false) imported = ok (.Ok (),t) ∧
        NoDemand xs.val t ∧ ({} : Slots).Enough sel changes (fun _ => true) := by
  have len : files.val.length = p.files.length := by simpa using congrArg List.length same
  have size : p.files.length = sel.link.source.files.size := by
    simpa using congrArg List.length chosen
  obtain ⟨xs,run,n,all⟩ := collected jobs p.files.length (len ▸ files.property) schedule.direct
  obtain ⟨t,merged,empty⟩ := merge inst imported files res flags lld xs all
  refine ⟨xs,run,n.trans size,?_,t,merged,empty,domain.enough {} changes⟩
  intro i lt
  obtain ⟨id,objects,_,ids,_⟩ := schedule.inputs i lt
  have atFile := (schedule.direct i lt).static.object
  rw [objects,id,List.getElem?_map] at atFile
  have bound : i < xs.val.length := by omega
  exact ⟨atFile,ids,by
    rw [List.getElem?_eq_getElem bound,all _ (List.getElem_mem bound),scanned (schedule.direct i lt)]⟩

#print axioms finish_fresh
#print axioms scanned
#print axioms collected
#print axioms production
end LinkReference.Equivalence.DriverProductionSlots
