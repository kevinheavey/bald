import DriverScanProgramsResult
import LinkShared
import DriverScanSeedsControls

/-! Duplicate occurrences must use their own placement and FileId.
Losing a row cannot be repaired by the fallback, even when its values
coincide. The positive batch exercises the skipped placement path. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanPrograms.Controls
open ScanHeardWitness (Toy some_ globals populated)
open DriverScanSeeds DriverProductionSlots
open DriverScanSeeds.Controls (input object)

private def both := alloc.vec.Vec.from [globals,globals] (by simp; scalar_tac)
private def one := alloc.vec.Vec.from [globals] (by simp; scalar_tac)

private def plan (rows : alloc.vec.Vec (Slice Std.U32)) : Plan Toy :=
  { template := {input with pie := true, common := {input.common with
      shared := true, lld := true, resolution := {input.common.resolution with file_globals := rows}}}
    targets := some_ [0#u32,1#u32]
    flags := some_ [6#u8,2#u8]
    decode := fun _ => 0#u16 }

private def program (x : BaldStage.Settings) : BaldStage.Program Toy :=
  ⟨x,[⟨object,fun _ => []⟩,⟨object,fun _ => []⟩],
    ⟨populated.common.resolution.globals.val,[globals.val,globals.val],fun _ _ => false⟩,
    fun _ _ => true⟩

variable (x : BaldStage.Settings)

private theorem columns : Columns (program x) (plan both) :=
  ⟨rfl,rfl,.cons rfl (.cons rfl .nil),rfl,by change 2 ≤ 2^32; decide⟩

theorem second :
    let j := jobs (program x) (plan both) 1
    j.file.val = 1 ∧ j.places = 1#u32 ∧ (context j).shared = false ∧
    bald_reloc_scan_loop.FileCx.global (context j) 2#usize = ok (some 1#u32) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  have at_ := (indexed (columns x) 1 (by change 1 < 2; decide)).2.1
  have obj : object = (jobs (program x) (plan both) 1).obj := Option.some.inj at_
  have h := lookup (columns x) 1 (by change 1 < 2; decide) 2#usize (by rw [← obj]; decide)
  dsimp only at h
  rw [← obj] at h
  exact h

local instance skipped : Calls Toy := {(inferInstance : Calls Toy) with
  function30 := fun _ _ => ok (some 0#u32)}

theorem missing :
    (jobs (program x) (plan one) 1).globals = globals ∧
    ¬ Scheduled (program x) (jobs (program x) (plan one)) (plan one).flags false := by
  refine ⟨rfl,fun h => ?_⟩
  have bad := (h.direct 1 (by change 1 < 2; decide)).static.fileGlobals
  change (none : Option (Slice Std.U32)) = some globals at bad
  cases bad

theorem duplicate :
    Prepared (program x) (plan both) ∧
    batch (jobs (program x) (plan both)) 2 = some [quiet,quiet] := by
  have direct (i : Nat) (lt : i < 2) : DirectFile (jobs (program x) (plan both) i) := by
    obtain ⟨id,obj,_,ids,_⟩ := indexed (columns x) i lt
    refine ⟨⟨?_,rfl,rfl,?_,?_,?_,?_⟩,0#usize,3#usize,rfl,by decide,?_⟩
    · obtain ⟨u,at_,eq⟩ := Option.map_eq_some_iff.mp obj
      rw [← eq]
      have mem := List.mem_of_getElem? at_
      simp only [program,List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
      rw [mem]
      rfl
    · exact DriverScanSeeds.Controls.static_input.localOnly
    · intro f _
      simp [jobs,plan,DriverProductionFeatures.hasIfunc]
    · rw [id]
      change (objects (program x)).val[i]? = _
      rw [(lengths (columns x)).1,List.getElem?_map,obj]
    · rw [id]
      exact ids
    · exact fun _ _ _ => ⟨0#u32,rfl,fun no => (no rfl).elim⟩
  refine ⟨⟨columns x,rfl,direct,?_⟩,?_⟩
  · intro i lt
    obtain ⟨id,_,_,_,row,_⟩ := indexed (columns x) i lt
    exact ⟨id,(lengths (columns x)).1,rfl,row,rfl,rfl⟩
  have a := scanned (direct 0 (by decide))
  have b := scanned (direct 1 (by decide))
  simp [batch,show List.range 2 = [0,1] from rfl,a,b]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A regular ELF64 input can still trip the parser's widened marker. -/
theorem widened :
    let b := LinkShared.second.set! 15 1
    DriverGnuDomain.regular b = true ∧ ¬ BaldStage.Unmarked b := by
  refine ⟨by decide +kernel,fun h => h.2 ?_⟩
  decide +kernel

#print axioms widened
#print axioms second
#print axioms missing
#print axioms duplicate
end LinkReference.Equivalence.DriverScanPrograms.Controls
