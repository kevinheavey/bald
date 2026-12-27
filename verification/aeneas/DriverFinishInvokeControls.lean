import Batteries.Tactic.OpenPrivate
import DriverPreFinishControls
import DriverFinishParseControls
import DriverFinishInvokeSlotsMir

/-! Run both direct pairs, with and without -s, across the two caller windows.
As in DriverPreFinishControls the input is the translated word-reader state.
The callbacks are fixture implementations, including a check that panics on
any unexpected caller slot. They are not claims about Rust callback behavior. -/
namespace LinkReference.Equivalence.DriverFinishInvoke.Controls
open Aeneas Aeneas.Std Result bald_args DriverFinishParse
open DriverPreFinish (project bytes)
open DriverPreFinish.Controls (eligible defaults)
open private DriverPreFinish.Controls.pair from DriverPreFinishControls
open private LinkReference.Equivalence.DriverFinishParse.Controls.calls from DriverFinishParseControls

private inductive Outcome where
  | continued | rejected | panic | other
  deriving BEq

private def check (strip reject : Bool) (driver : Driver) (diag : Nat := 7)
    (incremental : Bool := true) (slot : Option (Option String) := some none)
    (version : Option String := some "GNU") : Outcome :=
  match DriverPreFinish.Controls.pair strip with
  | none => .other
  | some s =>
    let c := project defaults s
    if !(eligible s && DriverPreFinish.run c none == some (DriverPreFinish.Exit.next c)) then .other else
    match (parse_selected (LinkReference.Equivalence.DriverFinishParse.Controls.calls reject) defaults.lldLink
        (fun _ => fail .panic) (fun _ => fail .panic) diag s driver incremental slot version).match with
    | .ok (.Ok (.Continue a),r,none) =>
      if (a.driver matches .Gnu) && (r.driver matches .Gnu) && r.diagnostics == 7 &&
          r.incremental && r.rejected == some none && a.common.version_banner == version &&
          a.common.inputs.val.length == 2 && a.common.strip_all == strip &&
          a.common.output_explicit && bytes a.common.output == [111,117,116] &&
          !a.macho.ld64_syntax && !a.macho.print_search_dirs && !a.elf.linking.ld_lld &&
          !a.elf.layout.control.ld_lld && !a.elf.linking.z_flags.symbols.ld_lld &&
          a.relink_ignored_args.first.isNone && a.relink_ignored_args.rest.val.isEmpty
      then .continued else .other
    | .ok (.Err _,r,banner) =>
      if (r.driver matches .Gnu) && r.diagnostics == 7 && r.incremental &&
          banner == version && r.rejected == some (some "rejected")
      then .rejected else .other
    | .vis (.fail .panic) _ => .panic
    | _ => .other

#guard check false false .Gnu == .continued
#guard check true false .Gnu == .continued
#guard check false true .Gnu == .rejected
#guard check true true .Gnu == .rejected
#guard (borrow (some "stale")).1 == false
#guard (borrow (some "stale")).2 == none
#guard check false false .Gnu (version := (borrow (some "stale")).2) == .continued
#guard check true true .Gnu (version := (borrow (some "stale")).2) == .rejected
#guard check false false .Ld == .panic
#guard check false false .Gnu 8 == .panic
#guard check false false .Gnu 7 false == .panic
#guard check false false .Gnu 7 true none == .panic
#guard check false false .Gnu 7 true (some (some "old")) == .panic

end LinkReference.Equivalence.DriverFinishInvoke.Controls
