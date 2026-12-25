import PartialLoop
import ResolveExtractPipeline

/-! The walk over the archive maps in a link without a linker script. It then holds back no reference, loads nothing
for a script and gives no reference another place. The scan's own calls keep it like this. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open PartialLoop
namespace ScanScript
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Walk := bald_resolve_map_walk.MapWalk (σ := σ)

/-- No linker script reads or defines a name. -/
def Plain (w : Walk (σ := σ)) : Prop := w.script = none

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem visit_plain {w w' : Walk (σ := σ)} {t v b} (plain : Plain w) (run : bald_resolve_map_walk.MapWalk.script_visit w t v = ok (b,w')) :
    b = false ∧ w' = w := by
  unfold bald_resolve_map_walk.MapWalk.script_visit at run
  rw [show w.script = none from plain] at run
  cases ok_inj run; exact ⟨rfl,rfl⟩

theorem allows_plain {w w' : Walk (σ := σ)} {t q r b} (plain : Plain w) (run : bald_resolve_map_walk.MapWalk.script_allows w t q r = ok (b,w')) :
    b = true ∧ w' = w := by
  unfold bald_resolve_map_walk.MapWalk.script_allows at run
  rw [show w.script = none from plain] at run
  cases ok_inj run; exact ⟨rfl,rfl⟩

theorem source_plain {w : Walk (σ := σ)} {t s o} (plain : Plain w) (run : bald_resolve_map_walk.MapWalk.script_source w t s = ok o) : o = none := by
  unfold bald_resolve_map_walk.MapWalk.script_source at run
  rw [show w.script = none from plain] at run
  obtain ⟨p,h,run⟩ := bound run
  cases ok_inj h
  exact (ok_inj run).symm

theorem extracted_plain {w w' : Walk (σ := σ)} {i v s g e} (plain : Plain w) (run : bald_resolve_map_walk.MapWalk.extracted w i v s g e = ok w') : Plain w' := by
  unfold bald_resolve_map_walk.MapWalk.extracted at run
  rw [show w.script = none from plain] at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  cases ok_inj run; rfl

theorem inspect_plain {M : Type} (inst : core.ops.function.Fn M Std.Usize _) {w w' : Walk (σ := σ)} {t m i v} (plain : Plain w)
    (run : bald_resolve_map_walk.MapWalk.inspect inst w t m i v = ok w') : Plain w' := by
  unfold bald_resolve_map_walk.MapWalk.inspect at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  split at run
  · cases ok_inj run; exact plain
  obtain ⟨o,_,run⟩ := bound run
  cases o with
  | none => cases ok_inj run; exact plain
  | some row =>
    obtain ⟨_,_,_⟩ := row
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run; exact plain

/-- A loop that inspects members. -/
local macro "inspects" run:ident plain:ident "at" top:ident step:ident : tactic => `(tactic| (
  unfold $top at $run:ident
  refine Gives.loops (fun x => Plain x.2) (post := Plain) ?_ $plain _ $run
  rintro ⟨it,w⟩ plain r step
  dsimp only at plain step
  unfold $step at step
  obtain ⟨⟨o,_⟩,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact plain
  | some i =>
    obtain ⟨_,h,step⟩ := bound step
    cases ok_inj step; exact inspect_plain _ plain h))

/-- `advance` brings the walk up to the member of a reference, over the members before it. -/
theorem advance_plain {M : Type} (inst : core.ops.function.Fn M Std.Usize _) {w w' : Walk (σ := σ)} {t m x r} (plain : Plain w)
    (run : bald_resolve_map_walk.MapWalk.advance inst w t m x r = ok w') : Plain w' := by
  have l1 {iter} {u u' : Walk (σ := σ)} {v} (p : Plain u) (run : bald_resolve_map_walk.MapWalk.advance_loop1 inst iter u t m v = ok u') : Plain u' := by
    inspects run p at bald_resolve_map_walk.MapWalk.advance_loop1 bald_resolve_map_walk.MapWalk.advance_loop1.body
  have l3 {iter} {u u' : Walk (σ := σ)} {v} (p : Plain u) (run : bald_resolve_map_walk.MapWalk.advance_loop3 inst iter u t m v = ok u') : Plain u' := by
    inspects run p at bald_resolve_map_walk.MapWalk.advance_loop3 bald_resolve_map_walk.MapWalk.advance_loop3.body
  have l5 {iter} {u u' : Walk (σ := σ)} {v} (p : Plain u) (run : bald_resolve_map_walk.MapWalk.advance_loop5 inst iter u t m v = ok u') : Plain u' := by
    inspects run p at bald_resolve_map_walk.MapWalk.advance_loop5 bald_resolve_map_walk.MapWalk.advance_loop5.body
  have l6 {iter} {u u' : Walk (σ := σ)} {v} (p : Plain u) (run : bald_resolve_map_walk.MapWalk.advance_loop6 inst iter u t m v = ok u') : Plain u' := by
    inspects run p at bald_resolve_map_walk.MapWalk.advance_loop6 bald_resolve_map_walk.MapWalk.advance_loop6.body
  have l8 {iter} {u u' : Walk (σ := σ)} {v} (p : Plain u) (run : bald_resolve_map_walk.MapWalk.advance_loop8 inst iter u t m v = ok u') : Plain u' := by
    inspects run p at bald_resolve_map_walk.MapWalk.advance_loop8 bald_resolve_map_walk.MapWalk.advance_loop8.body
  unfold bald_resolve_map_walk.MapWalk.advance at run
  obtain ⟨v,s,i⟩ := x
  obtain ⟨order,_,run⟩ := bound run
  obtain ⟨same,_,run⟩ := bound run
  obtain ⟨⟨o,empty⟩,_,run⟩ := bound run
  simp only [uncurry] at run
  split at run
  · obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run; exact plain
  split at run
  · obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,h,run⟩ := bound run
    have go := fun p => l3 p h
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run; exact go plain
  split at run
  · obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,h,run⟩ := bound run
    have go := fun p => l5 p h
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run; exact go plain
  · obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨u,h,run⟩ := bound run
    have mid := (fun p => l6 p h) plain
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,h,run⟩ := bound run
    have go := fun p => l8 p h
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run; exact go mid

#print axioms visit_plain
#print axioms allows_plain
#print axioms source_plain
#print axioms extracted_plain
#print axioms advance_plain
end ScanScript
