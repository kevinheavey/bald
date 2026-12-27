import DriverQuietRequiredDiag

/-! Exercise the real installed call with every other foreign call
failing. The original diagnostic input deliberately has a stale name. -/
open Aeneas Aeneas.Std Result
namespace DriverQuietRequired.Controls
open bald_undefined_diagnose

local instance : Foreign Unit := by constructor <;> exact Unit

private abbrev base : Calls Unit := by
  constructor <;> intros <;> exact fail .panic

local instance policy : bald_dso_selection_policy.Calls (Policy Unit) := by
  constructor <;> intros <;> exact fail .panic

private def inputs : UndefinedDiagnosticInputs (σ := Unit) :=
  ⟨false,false,false,none,Slice.new _,Slice.new _,.Default,.Fail,
    Slice.new _,Slice.from ["missing"] (by scalar_tac),false,false,false,.Keep⟩

private def res : bald_resolve_types.Resolution (σ := Unit) := by
  constructor
  case active_script_provides => exact .Resolved
  all_goals first
    | exact alloc.vec.Vec.new _
    | exact none
    | exact ()
    | exact false
    | exact 0#usize
    | exact ⟨alloc.vec.Vec.new _,none⟩
    | exact ⟨[]⟩

set_option maxHeartbeats 800000 in
private def elf : bald_dso_selection_policy.bald_args_elf.ElfArgs (σ := Policy Unit) := by
  repeat' first
    | exact alloc.vec.Vec.new _
    | exact none
    | exact false
    | exact ()
    | exact ""
    | exact default
    | constructor!

open bald_dso_selection_policy.required (RequiredSymbols)

theorem run :
    ((RequiredSymbols.new elf (Slice.new _) >>= RequiredSymbols.early) >>= fun names =>
      @diagnose_live_undefined Unit _ (install base policy) .alone () res
        { inputs with require_defined := names }) =
      ok (.Ok (),res,fun later => { res with file_globals := later.file_globals }) :=
  serial elf _ rfl base policy () res inputs rfl rfl rfl (by decide)

/-- A nonempty list reaches recovering_errors. In this world that call
panics, so silently accepting every required name would fail the test. -/
theorem nonempty :
    @bald_dso_selection_policy.required.check (Policy Unit) _ policy Unit
      diagnose_live_undefined.closure.Insts.CoreOpsFunctionFnMutTupleShared4SliceU8Bool
      inputs.require_defined res false () () = fail .panic := by
  have full : core.slice.Slice.is_empty inputs.require_defined = ok false := by rfl
  rw [bald_dso_selection_policy.required.check,full,bind_ok]
  change (fail .panic >>= _) = _
  simp

private def observed (args : UndefinedDiagnosticInputs (σ := Unit)) : Option Bool :=
  match (@diagnose_live_undefined Unit _ (install base policy) .alone () res args).match with
  | .ok (.Ok (),_,_) => some true
  | .vis (.fail .panic) _ => some false
  | _ => none

#guard observed inputs == some false
#guard observed { inputs with require_defined := Slice.new _ } == some true

-- A real, non-header root without any DSO must survive both operations.
private def rooted := { elf with dynamic := { elf.dynamic with
  require_defined := alloc.vec.Vec.from ["missing"] (by scalar_tac) } }

#guard (match (RequiredSymbols.new rooted (Slice.new _) >>= RequiredSymbols.early).match with
  | .ok names => names.val == ["missing"]
  | _ => false)

#print axioms run
#print axioms nonempty
end DriverQuietRequired.Controls
