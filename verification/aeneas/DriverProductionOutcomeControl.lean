import Control_bald_link_outcome
import Control_bald_driver_reports
import Control_bald_output_build_id

/-! Normal paths for complete_link on a local GNU ELF invocation. The
transaction manifest selects complete_link. The other selectors are
reports=bald_driver_reports::write_side_reports and
write=bald_output_build_id::write_build_id. -/
namespace DriverProductionOutcome
open Aeneas.Control Control_bald_link_outcome Control_bald_driver_reports Control_bald_output_build_id
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Follow every jump and consume one labelled arm per switch. Missing
blocks, aborts and exhausted fuel cannot produce a returning path. -/
def walk (p : Program) (choose : Nat → Choice) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | n+1, pc => do
    let some b ← p[pc]? | none
    match b.exit with
    | .abort => none
    | .ret => return [pc]
    | e =>
      let edge := match e with
        | .jump _ => Choice.jump
        | _ => choose pc
      let dst ← e.edges.lookup edge
      return pc :: (← walk p choose n dst)

def ops (p : Program) (pc : Nat) : List Op :=
  (p[pc]?.join.map Block.ops).getD []

theorem reports :
    walk fn_reports (fun _ => .other) 6 0 = some [0,19,20,40,41,42] ∧
    ops fn_reports 0 = [.assign "_9" "&(*_4).common.time_trace"] ∧
    ops fn_reports 20 = [.assign "_23" "&(*_4).common.reproduce"] ∧
    ops fn_reports 41 = [.assign "_40" "()", .assign "_0" "core::result::Result::Ok { _0: move _40 }"] :=
  ⟨rfl,rfl,rfl,rfl⟩

def branch (ok : Bool) : Choice :=
  .arm (if ok then "core::ops::control_flow::ControlFlow::Continue"
    else "core::ops::control_flow::ControlFlow::Break")

/-- ELF, GNU, no --noinhibit-exec, no dependency file, no cache path,
redirect, exe copy, retention, stats, incremental, rollback or parent. -/
def ordinary (valid reported blocked published : Bool) : Nat → Choice
  | 3 => branch valid
  | 8 => branch reported
  | 11 | 106 => .arm "true"
  | 12 | 13 | 74 | 104 | 111 | 118 | 128 => .arm "false"
  | 45 => .arm (if blocked then "true" else "false")
  | 64 => branch published
  | 71 => branch true
  | 18 | 50 | 134 | 138 => .other
  | _ => .jump

def complete (valid reported blocked published : Bool) :=
  walk fn_complete (ordinary valid reported blocked published) 80 0

/-- The absence of metadata reaches only the shared borrow passed to
whole. Neither a mutable slice nor a descriptor is passed to that call. -/
theorem noDescriptor :
    walk fn_write (fun _ => .other) 4 0 = some [0,111,112,113] ∧
    (ops fn_write 0).take 3 = [.assign "_3" "copy _2.cache",
      .assign "_4" "move _2.out", .assign "_5" "copy _2.build_id"] ∧
    ops fn_write 111 = [.assign "_17" "&_14",
      .assign "_19" "&(*_4) with_metadata(read _4.metadata)", .assign "_18" "(move _19,)",
      .call "_0" "bald_output_build_id::write_build_id::{impl core::ops::function::Fn<(&'_6 [u8],), ()> for bald_output_build_id::write_build_id::{closure}<'_0, '_1, '_2, '_3, '_4, '_5>}::call<'292, '293, '294, '295, '296, '297, '298, '308>(move _17, move _18)"] ∧
    ops fn_write 112 = [] ∧ ops fn_write 113 = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Bind each result to the discriminant actually read. In particular
the optional dependency and the warning veto have different selectors. -/
def testAt (p : Program) (pc : Nat) : Option Test := do
  let some b ← p[pc]? | none
  let .switch t _ _ := b.exit | none
  return t

theorem switches :
    testAt fn_write 0 = some (.variant "_5") ∧
    testAt fn_reports 0 = some (.variant "(*_9)") ∧
    testAt fn_reports 20 = some (.variant "(*_23)") ∧
    testAt fn_complete 3 = some (.variant "_13") ∧
    testAt fn_complete 8 = some (.variant "_21") ∧
    testAt fn_complete 18 = some (.variant "(*_45)") ∧
    testAt fn_complete 45 = some (.value "move _67") ∧
    testAt fn_complete 64 = some (.variant "_80") ∧
    testAt fn_complete 71 = some (.variant "_92") :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Pin the data flow as well as the edges. In particular _4 is the
output transaction, _1 the Par, and _36 the actual warning decision. -/
theorem sites :
    ops fn_complete 0 = [.assign "_16" "copy _2",
      .call "_15" "bald_input_cache_state::validate_recording<'248>(move _16)"] ∧
    (ops fn_complete 5).getLast? = some (.call "_23"
      "bald_driver_reports::write_side_reports<'281, '282, '283, '284, '285, '286, '287, '288>(move _24, move _25, move _26, move _27, move _28, move _29, move _30, move _31)") ∧
    ops fn_complete 10 = [.assign "_37" "copy (*_5).common.fatal_warnings", .assign "_39" "&(*_3)",
      .call "_38" "bald_args_diagnostics::{bald_args_diagnostics::Diagnostics}::fatal_warnings<'304>(move _39)"] ∧
    ops fn_complete 16 = [.assign "_40" "const false"] ∧
    ops fn_complete 17 = [.call "_36" "bald_args_diagnostics::warnings_block_output(move _37, move _38, move _40)"] ∧
    ops fn_complete 18 = [.assign "_45" "&(*_5).common.dependency_file"] ∧
    ops fn_complete 24 = [.call "_49" "bald_driver_reports::write_dependency_file_for_link<'354, '355, '356, '357, '358, '359>(move _50, move _51, move _54, move _55, move _56, move _60, move _61)"] ∧
    ops fn_complete 45 = [.assign "_67" "copy _36"] ∧
    ops fn_complete 46 = [.call "_68" "bald_error::fatal_warnings()"] ∧
    ops fn_complete 61 = [.assign "_83" "&(*_4)", .assign "_84" "&(*_1)",
      .call "_82" "bald_output_io::{bald_output_io::OutputTransaction}::publish<'377, '378>(move _83, move _84)"] ∧
    (ops fn_complete 173)[1]? = some (.assign "_0" "core::result::Result::Ok { _0: move _180 }") :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Event where
  | validate | reports | warnings | dependency | veto | publish | failure | success
  deriving DecidableEq, Repr

def observe : Nat → Option Event
  | 0 => some .validate
  | 5 => some .reports
  | 17 => some .warnings
  | 24 => some .dependency
  | 46 => some .veto
  | 61 => some .publish
  | 47 | 237 | 223 | 30 | 208 | 189 | 84 | 148 => some .failure
  | 173 => some .success
  | _ => none

def events (valid reported blocked published : Bool) :=
  (complete valid reported blocked published).map (·.filterMap observe)

theorem paths (valid reported blocked published : Bool) :
    events valid reported blocked published = some
      (if !valid then [.validate,.failure]
       else if !reported then [.validate,.reports,.failure]
       else if blocked then [.validate,.reports,.warnings,.veto,.failure]
       else [.validate,.reports,.warnings,.publish,if published then .success else .failure]) := by
  cases valid
  · rfl
  cases reported
  · rfl
  cases blocked
  · cases published <;> rfl
  · rfl

#print axioms reports
#print axioms noDescriptor
#print axioms switches
#print axioms sites
#print axioms paths
end DriverProductionOutcome
