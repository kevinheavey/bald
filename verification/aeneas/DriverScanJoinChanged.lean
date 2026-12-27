import DriverScanJoinRun
import DriverScanDirect

/-! Keep the parsed relocation, target slice and caller fixed while
changing the provider's flag byte. Separately turn off SHF_ALLOC and
check the translated skip with arbitrary scanner and demands. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoinChanged
open DriverScanJoinControls DriverScanJoinCaller DriverScanJoinRun
open DriverScanSeeds DriverScanDirect Scan.Static Scan.Loop
open bald_reloc_scan_x86_64.bald_reloc_scan_loop
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {v : BaldStage.Parsed World} {r : bald_elf_abi.Rela}

theorem change (h : Measured v r) :
    globalAt (context (inputs v 6#u8 6#u64)) (row r).symbol = some 1#u32 ∧
    ifuncAt (context (inputs v 6#u8 6#u64)) r = none ∧
    ifuncAt (context (inputs v 22#u8 6#u64)) r = some (.Global 1#u32) ∧
    ¬ Use (context (inputs v 22#u8 6#u64)) r := by
  have id (flag : Std.U8) :
      globalAt (context (inputs v flag 6#u64)) (row r).symbol = some 1#u32 := by
    unfold globalAt
    change (if v.file.first_global.val ≤ (row r).symbol then globals.val[(row r).symbol - v.file.first_global.val]? else none) = _
    rw [h.1,h.2.2.1]
    rfl
  refine ⟨id _,?_,?_,?_⟩
  · rw [ifuncAt,id]
    change (if 6#u8 &&& 16#u8 = 0#u8 then none else some (bald_got_key.GotTarget.Global 1#u32)) = _
    rw [ite_eq_left (by decide)]
  · rw [ifuncAt,id]
    change (if 22#u8 &&& 16#u8 = 0#u8 then none else some (bald_got_key.GotTarget.Global 1#u32)) = _
    rw [ite_eq_right (by decide)]
  · intro use
    obtain ⟨g,flag,atId,read,_,off⟩ := use.flags
    cases Option.some.inj ((id _).symm.trans atId)
    have eq : 22#u8 = flag := Option.some.inj read
    subst flag
    exact absurd off (by decide)

theorem skip (h : Measured v r) :
    let t := inputs v 6#u8 0#u64
    ∀ x : X86 (σ := World), ∀ d : demands.Demands,
      scan_section (target (σ := World)) x (context t) t.places 1#usize d = ok (.Ok (),x,d) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,whole,_⟩ := h
  have static := whole.1.static
  have len : 8 = v.file.sections.val.length := by
    have bounds := whole.2.2.1
    rw [access.bounds] at bounds
    have eq : (rows first).len = v.file.sections.len := by
      have ends := congrArg core.ops.range.Range.end (ok.injEq.mp bounds)
      exact ends
    have same := congrArg UScalar.val eq
    simp only [Slice.len_val] at same
    exact same
  let t := inputs v 6#u8 0#u64
  have tables : DriverScanTargets.Tables access (program v) (stage 0#u64) t := by
    refine ⟨rfl,?_,fun _ => rfl,rfl⟩
    intro z slot
    cases (show v = z from Option.some.inj slot)
    exact len
  have still : DriverScanSeeds.Static t :=
    ⟨static.wide,static.fixed,static.exe,static.localOnly,static.ordinary,static.object,static.fileGlobals⟩
  have small : (1#usize).val < t.obj.sections.val.length := by
    change 1 < v.file.sections.val.length
    rw [← len]; decide
  exact fun x d => (DriverScanTargetsDispatch.dispatch tables still (placed _) _ small x d).1 (unallocated v)

#print axioms change
#print axioms skip
end LinkReference.Equivalence.DriverScanJoinChanged
