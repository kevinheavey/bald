import WasmSmallLink
import WasmStepsNative

/-! The small link by Bald's own steps, with a parser that knows only the member of the archive. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_resolve ParseRun WasmModel WasmSmallLink
open WasmChosen (Stands Read)
namespace WasmSmallSteps

instance types : bald_wasm_archive_resolve.Foreign Plain := by constructor <;> intros <;> exact Unit

/-- What returns something that it takes, returns that. The rest has no value. -/
instance calls : bald_wasm_archive_resolve.Calls Plain := by
  constructor <;> (intros; first | exact ok () | exact ok (.Ok callee) | exact ok (none,‹_›) | exact ok ‹_› | exact ok true | exact fail .undef)

/-- That an archive had an object changes nothing here. -/
theorem read_member : Stands callee' {callee with lazy := true} ∧ Read callee' {callee with lazy := true} := by
  have s := stands_callee
  have r := read_callee
  exact ⟨⟨⟨s.tidy.names,s.tidy.once,s.tidy.after,s.tidy.unrejected⟩,fun i sy h => by
    obtain ⟨x,a,b,c,d⟩ := s.symbol i sy h
    exact ⟨x,a,b,c,⟨d.functions,d.globals,d.tags,d.there⟩⟩,s.groups,s.member⟩,⟨r.size,r.kinds,r.tags,r.fresh⟩⟩

theorem parser (opts : bald_wasm_options.Options) : WasmStepsNative.Parses (fun _ => callee') opts [library] fun _ => True where
  parse _ _ _ run := by cases same run; exact read_member
  taken _ run := by
    refine ⟨trivial,fun o e => ?_⟩
    have := same run
    simp only [Prod.mk.injEq] at this
    rw [← this.1] at e; cases e
  ahead _ _ _ _ := trivial

/-- **So the steps keep what the rounds need.** -/
theorem kept (opts : bald_wasm_options.Options) (rows : List (Slice Std.Usize)) :
    WasmSteps.Native (fun _ => callee') rows (WasmStepsNative.steps (σ := Plain)) (WasmStepsNative.ours opts [library] rows fun _ => True) :=
  WasmStepsNative.native (parser opts)

#print axioms kept
end WasmSmallSteps
