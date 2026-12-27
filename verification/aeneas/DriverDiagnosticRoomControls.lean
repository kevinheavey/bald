import DriverDiagnosticRoom
import UndefinedCandidatesCases

/-! Focused controls for the pinned undefined-diagnose translation and its
Unit foreign-call fixture. Run after compiling UndefinedCandidatesCases. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverDiagnosticRoom.Controls
open bald_undefined_collect UndefinedCandidatesCases

-- Index 0 is stale, 1 is still undefined, 2 is visited by the tail.
#guard prefixCheck [3,0,0] [0,1] 2
#guard !prefixCheck [3,0,0] [0] 2
-- Duplicate or out-of-range entries cannot make up for an omitted index.
#guard !prefixCheck [0,0] [0,0] 2
#guard !prefixCheck [0,0] [0,7] 2

private def rows (_ : bald_input_types.ObjectFile (σ := Unit)) (_ : Nat) : List bald_elf_abi.Rela :=
  [⟨16#u64,1#u64,0#i64⟩,⟨24#u64,2#u64,0#i64⟩]

private def inputs : UndefinedDiagnosticInputs (σ := Unit) :=
  ⟨false,false,false,none,Slice.new _,Slice.from [object,object] (by scalar_tac),
    .Default,.Fail,Slice.new _,Slice.new _,false,false,false,.Keep⟩

private theorem reads (sec : Std.Usize) : Reads object sec (rows object sec.val) := by
  let rs := Slice.from (rows object 0) (by unfold rows; scalar_tac)
  refine ⟨.Full rs,.Full ⟨rs,0⟩,rfl,rfl,?_⟩
  refine .cons (it' := .Full ⟨rs,1⟩) ?_
    (.cons (it' := .Full ⟨rs,2⟩) ?_ (.nil (it' := .Full ⟨rs,2⟩) ?_))
  all_goals exact bind_ok _ _

/-- The first item alone cannot certify the two-record section. -/
theorem truncated : ¬ Decoded object (fun i => (rows object i).take 1) := by
  intro decoded
  let rs := Slice.from (rows object 0) (by unfold rows; scalar_tac)
  obtain ⟨table,it,lookup,start,short⟩ := decoded 0#usize (by change 0 < 1; decide) (.Full rs) rfl
  obtain ⟨t,j,lookup',start',full⟩ := reads 0#usize
  have eq : table = t := by simpa using lookup.symm.trans lookup'
  subst t
  have eq : it = j := by simpa using start.symm.trans start'
  subst j
  cases short with
  | cons one stop =>
    cases full with
    | cons one' more =>
      have eq := one.symm.trans one'
      simp only [Result.ok.injEq,Prod.mk.injEq] at eq
      cases eq.2
      cases stop with
      | nil last =>
        cases more with
        | cons next _ => have := last.symm.trans next; simp at this

/-- Reusing one object twice charges four records. No condition on the
candidate marks or the visibility of the symbols is needed for capacity. -/
theorem twoFiles (globals fileGlobals) : Room globals fileGlobals inputs := by
  apply room (rows := rows) rfl
  · intro obj mem
    change obj ∈ [object,object] at mem
    have eq : obj = object := by simpa using mem
    subst obj
    exact fun sec _ _ _ => reads sec
  · change 4 ≤ Std.Usize.max
    scalar_tac

#guard (inputs.files.val.map (fileCount rows)).sum == 4

private def names : Slice bald_input_types.GlobalId := Slice.from [0#u32,1#u32] (by scalar_tac)

private def resolution (ids : alloc.vec.Vec bald_input_types.GlobalId) (tail : Std.Usize)
    (strong : Std.U32) : bald_resolve_types.Resolution (σ := Unit) where
  lld_symbol_ranks := alloc.vec.Vec.new _
  lazy_definitions := alloc.vec.Vec.new _
  lazy_default_versions := alloc.vec.Vec.new _
  name_hash_keys := ()
  globals := alloc.vec.Vec.from [global 0#u8 0#u32,global 0#u8 strong] (by scalar_tac)
  values := alloc.vec.Vec.new _
  file_globals := alloc.vec.Vec.from [names,names] (by scalar_tac)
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
  strong_dynamic_references := alloc.vec.Vec.new _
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

/-- Observe the check and the actual Rust Result separately. A translation
failure cannot count as either a refusal or a successful diagnosis. -/
private def observe (tail : Std.Usize) (strong : Std.U32)
    (ids : alloc.vec.Vec bald_input_types.GlobalId := alloc.vec.Vec.from [0#u32] (by scalar_tac)) :
    Bool × Option Bool :=
  let res := resolution ids tail strong
  (checkedPrefix res, match (diagnose_live_undefined .alone () res inputs).match with
    | .ok (.Err _,_,_) => some true
    | .ok (.Ok _,_,_) => some false
    | _ => none)

-- File(0) is encoded by 3. The second relocation in each file names global 1.
#guard observe 1#usize 3#u32 == (true,some true)
-- Advancing the tail past the unlisted global loses the error.
#guard observe 2#usize 3#u32 == (false,some false)
-- Restoring the index to the prefix restores both coverage and refusal.
#guard observe 2#usize 3#u32 (alloc.vec.Vec.from [0#u32,1#u32] (by scalar_tac)) == (true,some true)
-- A weak reference still passes traversal coverage but needs no diagnosis.
#guard observe 1#usize 0#u32 == (true,some false)

#print axioms truncated
#print axioms twoFiles
end bald_undefined_diagnose.DriverDiagnosticRoom.Controls
