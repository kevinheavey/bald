import DriverProductionSlots
import DriverScanSeedsControls

/-! An ordinary loaded range and a second file with real requests.
The projection must preserve both the file and symbol in a local key. -/
open Aeneas Aeneas.Std Result GotTables
namespace LinkReference.Equivalence.DriverProductionSlots.Controls
open DriverScanSeeds DriverScanSeeds.Controls

theorem loaded : ∃ x, start input = ok x ∧
    (do
      let (_,_,d) ← bald_reloc_scan_x86_64.bald_reloc_scan_loop.scan_sections
        (_root_.Scan.Static.target (σ := ScanHeardWitness.Toy)) x (context input)
        input.places ⟨1#usize,2#usize⟩ fresh
      finishFile d) = ok quiet := by
  obtain ⟨x,init,_,run⟩ := positive
  exact ⟨x,init,by simp only [run,bind_ok,uncurry,finish_fresh]⟩

def needs : Demands :=
  {fresh with
    got :=
      .from [.Addr (.Global 3#u32),.TpOff (.Local 1#u32 7#u32)] (by simp; scalar_tac)}

def second : Scan :=
  {quiet with
    got :=
      .from [.Addr (.Global 3#u32),.TpOff (.Local 1#u32 7#u32)] (by simp; scalar_tac)}

theorem nonempty : finishFile needs = ok second ∧
    count [quiet,second] = 2 ∧
    asked (fun _ => true) [quiet,second] =
      [.Addr (.Global 3#u32),.TpOff (.Local 1#u32 7#u32)] ∧
    asked (fun _ => false) [quiet,second] = [.TpOff (.Local 1#u32 7#u32)] := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [finishFile,finish.project,layout.project,fresh,quiet,copyVec,needs,second,
      finish.entry,layout.entry,finish.symbol,layout.symbol,
      bald_reloc_scan_loop.demands.Demands.finish,
      bald_reloc_scan_loop.bald_reloc_scan.ScanResult.deduped,
      bald_reloc_scan_loop.bald_reloc_scan.dedup]
  · simp [count,quiet,second]
  · simp [asked,quiet,second,stays,List.filter_cons]
  · simp [asked,quiet,second,stays,List.filter_cons]

theorem rejected (t) : ¬ NoDemand [quiet,second] t := by
  intro h
  have none := h.noneAsked (fun _ => false)
  rw [nonempty.2.2.2] at none
  contradiction

#print axioms loaded
#print axioms nonempty
#print axioms rejected
end LinkReference.Equivalence.DriverProductionSlots.Controls
