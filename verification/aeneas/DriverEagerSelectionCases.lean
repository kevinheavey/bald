import ResolveExtractTypes

/-! The load-order option distinguishes None from Some(empty). A lazy
member between direct objects exercises the shipped map with every unrelated foreign call disabled. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_types
namespace DriverEagerSelectionCases

local instance : Foreign Unit := by constructor <;> exact Nat
local instance : Calls Unit := by constructor <;> intros <;> exact fail .undef

def EagerLoadOrder : Option Bool :=
  match (Selection.eager (.new Bool)).match with
  | .ok s => some s.load_order.isSome
  | _ => none

def EagerObjectMask : List Bool :=
  let member : bald_input_types.MemberUnit :=
    ⟨(false, id), false, toStr "m", 0#u32, 3#u32, (3#u32, id),
      .from [] (by scalar_tac), ⟨.Deferred (1 : Nat), .from [] (by scalar_tac)⟩⟩
  let files : Slice bald_input_types.LoadedFile :=
    .from [.Eager (7 : Nat), .Lazy member, .Eager (11 : Nat)] (by scalar_tac)
  match (eager_inputs bald_input_types.LoadedFile.Insts.Bald_resolve_extract_typesExtractionInput
      files).match with
  | .ok mask => mask.val
  | _ => []

end DriverEagerSelectionCases
