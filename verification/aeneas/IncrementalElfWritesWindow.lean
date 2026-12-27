import IncrementalElfWrites
import PlanServes

/-! From the section and window checks to a writer step. The section keeps
its size and has no new slack to refill. Its relocation windows can be nonempty. -/
open Aeneas Aeneas.Std Result WindowGaps
open PatchedLink (Piece Steady)
open bald_output_patch_validate (section_output window_patch ValidatedWindowPatch)
namespace IncrementalElf.Production

/-- Transport the validated window to the separately translated writer. -/
def operation {σ : Type} [bald_output_patch_windows.Foreign σ] (w : ValidatedWindowPatch) :
    PatchedFile.Op (σ := σ) :=
  .Window ⟨PlanServes.range w.output,w.input,PlanServes.view w.windows,PlanServes.range w.slot⟩

/-- A live contribution has its bytes in the input and its room in the map.
The locations are checked by the translated functions, including the endpoints. -/
theorem window {σ : Type} [bald_output_patch_windows.Foreign σ]
    (map data : Slice Std.U8) (source : Std.Usize) (offset size : Std.U64)
    (v : PlanServes.V.View) (l : Windows) (shows : PlanSections.Shows v l)
    (p q : Piece Std.U8) (steady : Steady p q (Inside l))
    (start : offset.val = q.start) (len : size.val = q.bytes.length)
    (sourceBound : source.val ≤ data.val.length)
    (input : (data.val.drop source.val).take size.val = q.bytes)
    (room : q.start + q.bytes.length ≤ q.stop) (bound : q.stop ≤ map.val.length)
    (ordered : Ordered q.bytes.length 0 l) :
    ∃ o w, section_output (some offset) size map.len = ok (.Ok (some o)) ∧
      window_patch data source o o v = ok (.Ok w) ∧
      ∀ f sections, PatchedFile.Serves f sections map.val.length (map.val[·]?) p q
        (some (operation (σ := σ) w)) := by
  have limit : map.len.val = map.val.length := by simp
  rcases PlanSections.output_exact offset size map.len with ⟨_,_,run,o,rfl,a,b⟩ | ⟨no,_⟩
  swap
  · omega
  have n : o.end.val - o.start.val = q.bytes.length := by omega
  rcases PlanSections.window_exact data source o o v shows (by omega) with
    ⟨_,w,check,out,slot,windows,bytes⟩ | ⟨no,_⟩
  · refine ⟨o,w,run,check,fun f sections => ?_⟩
    unfold operation
    rw [out,slot,windows]
    exact .window _ l steady (PlanServes.shows shows) ordered (a.trans start)
      (by change o.end.val = _; omega) (by rw [bytes,n,← len,input]) rfl room
      (by change o.end.val ≤ _; omega)
  · have h := congrArg List.length input
    simp only [List.length_take,List.length_drop] at h
    exact False.elim (no ⟨by omega,by rw [n]; exact ordered⟩)

/-- A live section one byte past the end is refused, even before copying. -/
theorem rejected (offset size : Std.U64) (limit : Std.Usize)
    (past : limit.val < offset.val + size.val) :
    ∃ e, section_output (some offset) size limit = ok (.Err e) := by
  rcases PlanSections.output_exact offset size limit with ⟨fits,_⟩ | ⟨_,err⟩
  · omega
  · exact err

#print axioms window
#print axioms rejected
end IncrementalElf.Production
