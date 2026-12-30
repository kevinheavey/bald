import WasmArchiveResolve

/-! The steps of a link without bitcode, with one archive member. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_resolve
namespace WasmStepsCases

/-- Nothing that an example reaches uses these types. -/
instance : bald_wasm_archive_rounds.Foreign Unit := by constructor <;> intros <;> exact Unit
instance : bald_wasm_archive_resolve.Foreign Unit := by constructor <;> intros <;> exact Unit

/-- What returns something that it takes, returns that. The rest has no value. -/
instance : bald_wasm_archive_rounds.Calls Unit := by constructor <;> (intros; first | exact ok () | exact ok ‹_› | exact ok true | exact fail .undef)
instance : bald_wasm_archive_resolve.Calls Unit := by constructor <;> (intros; first | exact ok () | exact ok ‹_› | exact ok true | exact fail .undef)

def slice {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : Slice α := .from l h

/-- Nothing reports a phase. -/
def phase : Dyn (fun d => core.ops.function.Fn d Str Unit) := ⟨Unit,⟨⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩,fun _ _ => ok ()⟩,()⟩

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | exact phase | constructor!)

/-- Nothing is asked for, and one member offers one name. -/
def run : archive_resolve.steps.Run := by any
def quiet : archive_resolve.steps.Run := {run with
  lto := {run.lto with dirty := false, extraction_processed := 0#usize, inputs := .new _}
  member_definitions := slice [slice [7#usize]] }
def state : state.State := by any

def steps := archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal

def result {α : Type _} {β : Type} (m : Result α) (f : α → β) : Option β :=
  match m.match with
  | .ok x => some (f x)
  | _ => none

/-- There is nothing to compile. -/
def StepsNothing : Option Bool := result (steps.generate quiet state) fun r => r.1 matches .Ok .Nothing

/-- The rounds get the names of every member. -/
def StepsOffers : Option Nat := result (steps.context quiet) (·.offers.val.length)

/-- No bitcode refers to a name. -/
def StepsReferences : Option Nat := result (bald_wasm_lto.lto.Lto.new_references quiet.lto state.known.names state.known.needed) fun
  | (.Ok l,_) => l.val.length
  | _ => 1

end WasmStepsCases
