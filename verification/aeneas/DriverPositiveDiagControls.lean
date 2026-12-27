import DriverPositiveDiag

/-! The successful caller must not read the files. Fail unexpected foreign
calls, and model a missing required symbol separately from candidate errors. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverPositiveDiag.Controls
open bald_undefined_collect.candidates

local instance : Foreign Unit := by constructor <;> exact Unit

local instance : Calls Unit := by
  constructor
  case function18 => exact fun _ _ _ => ok "missing"
  case function21 =>
    exact fun _ names _ _ _ _ => if names.val.isEmpty then ok (.Ok ()) else ok (.Err "missing")
  case function35 => exact fun _ _ => ok ()
  all_goals intros; exact fail .panic

private theorem contract : EmptyRequired Unit := by
  intro names res diag empty
  change (if names.val.isEmpty then ok (.Ok ()) else ok (.Err "missing") :
    Result (core.result.Result Unit String)) = _
  simp [empty]

private def inputs : UndefinedDiagnosticInputs (σ := Unit) :=
  ⟨false,false,false,none,Slice.new _,Slice.new _,.Default,.Fail,
    Slice.new _,Slice.new _,false,false,false,.Keep⟩

private def defined : bald_resolve_types.Global (σ := Unit) :=
  ⟨(),1#u32,.LinkerDefined,1#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def weak (strong : Std.U32) : bald_resolve_types.Global (σ := Unit) :=
  { defined with strong, «def» := .WeakUndef, rank := 0#u8 }

private def resolution (ids : alloc.vec.Vec bald_input_types.GlobalId) (tail : Std.Usize)
    (strong : Std.U32) : bald_resolve_types.Resolution (σ := Unit) where
  lld_symbol_ranks := alloc.vec.Vec.new _
  lazy_definitions := alloc.vec.Vec.new _
  lazy_default_versions := alloc.vec.Vec.new _
  name_hash_keys := ()
  globals := alloc.vec.Vec.from [defined,weak strong] (by scalar_tac)
  values := alloc.vec.Vec.new _
  file_globals := alloc.vec.Vec.new _
  shards := ⟨alloc.vec.Vec.new _,none⟩
  start_stop_defined := alloc.vec.Vec.new _
  start_stop_renamed := alloc.vec.Vec.new _
  linker_aliases := alloc.vec.Vec.new _
  defsym_aliases := alloc.vec.Vec.new _
  has_common := false
  mixed_tls := false
  undefined := ids
  undefined_tail := tail
  positional_history := alloc.vec.Vec.new _
  strong_dynamic_references := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  absolute_assigned := alloc.vec.Vec.new _
  fixed_assigned := alloc.vec.Vec.new _
  moving_absolute_assigned := alloc.vec.Vec.new _
  script_symbols := alloc.vec.Vec.new _
  dso_name_globals := alloc.vec.Vec.new _
  rejected_symbols := alloc.vec.Vec.new _
  active_script_provides := .Resolved
  script_locals := ⟨[]⟩
  inherited_version_nodes := none
  original_script_defs := ⟨[]⟩
  discarded_dynamic_sizes := ⟨[]⟩
  excluded_visibility := none
  gc_parents := none
  gc_dead_globals := alloc.vec.Vec.new _
  undefined_assigned := alloc.vec.Vec.new _
  script_sections := none
  cross_ref_sections := none
  debug_unwraps := alloc.vec.Vec.new _

private def ids : alloc.vec.Vec bald_input_types.GlobalId :=
  alloc.vec.Vec.from [0#u32,0#u32] (by scalar_tac)

private def good := resolution ids 1#usize 0#u32

/-- A stale entry is visited twice. A weak tail entry is visited once.
The pre-existing strong dynamic reference must be preserved. -/
theorem completes : diagnose_live_undefined .alone () good inputs =
    ok (.Ok (),good,fun later => { good with file_globals := later.file_globals }) := by
  exact serial contract () good inputs rfl rfl rfl rfl (by decide)

private def observe (res : bald_resolve_types.Resolution (σ := Unit))
    (args : UndefinedDiagnosticInputs (σ := Unit)) : Option Bool :=
  match (diagnose_live_undefined .alone () res args).match with
  | .ok (.Ok (),_,_) => some true
  | .ok (.Err _,_,_) => some false
  | _ => none

#guard observe good inputs == some true
#guard observe good { inputs with require_defined := Slice.from ["missing"] (by scalar_tac) } == some false

private def invalid := resolution (alloc.vec.Vec.from [2#u32] (by scalar_tac)) 1#usize 0#u32
#guard !ready invalid
#guard observe invalid inputs == none

private def count (res : bald_resolve_types.Resolution (σ := Unit)) : Option Nat :=
  match (undefined_candidates res.globals.deref (res.undefined.deref,res.undefined_tail)
      res.start_stop_defined.deref ⟨false,false,false,false⟩).match with
  | .ok cs => some cs.val.length
  | _ => none

-- A file reference (3 encodes file zero) is also found via the explicit list.
private def fileRef := resolution (alloc.vec.Vec.from [1#u32] (by scalar_tac)) 2#usize 3#u32
#guard DriverDiagnosticRoom.checkedPrefix fileRef
#guard !ready fileRef
#guard count fileRef == some 1

-- A forced reference needs a candidate. Moving the tail can conceal it
-- from traversal but cannot fool the global test or the coverage check.
#guard count good == some 0
#guard !ready (resolution ids 1#usize 1#u32)
#guard count (resolution ids 1#usize 1#u32) == some 1
#guard !ready (resolution ids 2#usize 1#u32)
#guard !DriverDiagnosticRoom.checkedPrefix (resolution ids 2#usize 1#u32)
#guard count (resolution ids 2#usize 1#u32) == some 0

#print axioms completes
end bald_undefined_diagnose.DriverPositiveDiag.Controls
