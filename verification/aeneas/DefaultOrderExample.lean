import DefaultOrder
import OrdinarySections

/-! `arrange` for the sections of `SampleSections`. -/
open Aeneas Aeneas.Std Result bald_layout_default_order
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
set_option maxRecDepth 4000
namespace DefaultOrderExample
open LoadStage OrderCalls Sample

/-- **The sections are what `arrange` asks for.** -/
theorem inputs (now : Bool) : DefaultOrder.Inputs now outs := by
  obtain ⟨a,b,c,d,e⟩ := names
  have few : outs.val.length = 5 := by rw [outs_]; rfl
  refine ⟨by rw [few]; scalar_tac,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,fun s m r _ => plains now s m r,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_⟩
  all_goals first
    | decide
    | exact fun _ h => absurd h (by decide)
    | exact fun _ => by decide
    | exact ⟨fun _ => by decide,fun _ => by decide⟩
    | exact fun _ _ h => absurd (short (by simp [note,text,made])) h

/-- The names in GNU ld's script do not matter here, as every section has memory. -/
instance names_ : bald_layout_builtin_order.Foreign Unit where
  function0 := ok (Array.make 94#usize (List.replicate 94 (Slice.new _)) (by simp))

def link (now : Bool) : Given.Rules := { lld := false, now, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false }
def ranks : core.ops.function.FnOnce Unit Unit (alloc.vec.Vec Std.Usize) := ⟨fun _ _ => ok (alloc.vec.Vec.new _)⟩

/-- **The five sections get an order that the layout can use**, with lazy binding and without. -/
theorem example_arranged (now shared : Bool) : ∃ (order : alloc.vec.Vec Given.Id) (outs' : Slice Step.Section) (ss : List Step.Section),
    arrange (σ := Unit) ranks (over given outs) (link now) 62#u16 shared () = ok (order,over given outs') ∧ (order.val.map DefaultOrder.number).Perm (List.range 5) ∧
      LoadBody.Ordered outs' order.slice ss ∧ Usual ss ∧ ss.length = 5 ∧ RankFits.Placed (over OrderStage.sorted outs') order.val := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests now
  have few : outs.val.length = 5 := by rw [outs_]; rfl
  obtain ⟨order,outs',align,run,perm,len,-,all,final,pairs,-⟩ := DefaultOrder.arranged (σ := Unit) ⟨⟨_,rfl⟩⟩ (link := link now) ⟨rfl,rfl,rfl,rfl,rfl⟩
    (traits := {pages := ⟨4096#u64,4096#u64⟩,separate := .Code,relro := true,lazy := 0#u64,bss := none,word := 8#u64,apart := false}) rfl tests (inputs now) ranks () ⟨_,rfl⟩ shared
  rw [few] at perm len
  obtain ⟨ss,ordered,usual,count,-⟩ := DefaultOrder.usable perm len (fun s m => (all s m).2) final
  exact ⟨order,outs',ss,run,perm,ordered,usual,count,pairs⟩

#print axioms example_arranged
end DefaultOrderExample
