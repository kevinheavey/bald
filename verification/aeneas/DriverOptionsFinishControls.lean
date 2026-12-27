import DriverOptionsFinishDirect
import CommandCases

/-! The full translated default, direct input loop, parser continuation
and both finish calls. The error control records what map_err observes. -/
namespace DriverOptionsFinish.Controls
open Aeneas Aeneas.Std Result bald_args

private def roots : Roots where
  samePath path text := path == text.val
  sdk _ := some 42#u32

private def observe (s : PS Unit) (pe linking : Bool) (why : Str) :=
  (why.val,pe,linking,s.macho.syslibroot.val.length,s.input.default_dirlist,s.optimization.args.gold)

private def run (strip : Bool) : Bool :=
  let args := DriverParsedState.argv strip ["a.o","b.o"]
  let line := Slice.from (args.map fun w => if h : w.toByteArray.size ≤ U32.max then toStr w h else toStr "") (by
    simp [args,LinkReference.Equivalence.DriverGnuDomain.argv]
    split <;> simp <;> scalar_tac)
  let front : DriverParsedState.FrontCalls Unit :=
    ⟨fun _ _ _ _ => none,fun _ _ => none⟩
  let notes : DriverParsedState.Ops :=
    ⟨fun h _ => h,fun v _ => v,fun _ _ => ([],.error "unexpected package")⟩
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    DriverParsedState.parse front notes 15 args line s
      ⟨none,none,none,s.input.native_argv,alloc.vec.Vec.new _,false,true⟩).match with
  | .ok (.continued log t) =>
    match (finishOptions roots observe t false true).match with
    | .ok (.Ok _,u) => log == DriverParsedState.trace 15 && u.input.inputs.val.length == 2 &&
        u.common.args.strip_all == strip && !u.common.cross_driver_options &&
        !u.optimization.args.gold && u.input.default_dirlist.isNone && u.macho.syslibroot.val.isEmpty
    | _ => false
  | _ => false

#guard run true
#guard run false

private def test (f : PS Unit → Bool) : Bool :=
  match (bald_args_state.ParseState.Insts.CoreDefaultDefault.default (σ := Unit)).match with
  | .ok s => f s
  | _ => false

#guard test fun s =>
  let a := {s with
    common.mode := .Gnu (.Executable false), common.gold := true,
    input.default_dirlist := some "P,ab::c:", macho.platform.source := .Legacy,
    macho.syslibroot := alloc.vec.Vec.from [(toStr "sdk").val] (by scalar_tac)}
  match (finishOptions roots observe a false true).match with
  | .ok (.Ok _,t) => t.optimization.args.gold && t.input.default_dirlist.isNone &&
      t.input.lib_dirs.val == [(toStr "ab").val,(toStr "c").val] && t.macho.platform.version.2.2 == 42#u32
  | _ => false

#guard test fun s =>
  let a := {s with
    common.mode := .Lld ⟨true,true,false⟩, common.gold := true,
    input.default_dirlist := some "pending",
    macho.syslibroot := alloc.vec.Vec.from [(toStr "a").val,(toStr "/").val] (by scalar_tac)}
  match (finishOptions roots observe a true false).match with
  | .ok (.Err e,t) =>
    e == ((toStr "-shared and -pie may not be used together").val,true,false,0,some "pending",false) &&
      t.macho.syslibroot.val.isEmpty
  | _ => false

#guard test fun s =>
  let a := {s with
    common.mode := .Gnu (.Relocatable false),
    diagnostics.args.gdb_index := true, common.args.strip_all := true}
  match (finishOptions roots observe a false true).match with
  | .ok (.Ok _,t) => t.common.args.strip_all && !t.diagnostics.args.gdb_index
  | _ => false

#guard test fun s =>
  let a := {s with
    common.mode := .Lld ⟨false,false,true⟩, common.args.strip_all := true,
    common.args.strip_debug := true, common.gold_or_mold := true, diagnostics.args.gdb_index := true}
  match (finishOptions roots observe a false true).match with
  | .ok (.Ok _,t) => !t.common.args.strip_all && !t.common.args.strip_debug && !t.diagnostics.args.gdb_index
  | _ => false

#guard test fun s =>
  let a := {s with
    common.mode := .Lld ⟨false,false,true⟩, diagnostics.args.gdb_index := true,
    common.gold := true, common.args.strip_all := true}
  match (finishOptions roots observe a false true).match with
  | .ok (.Err e,t) => e.1 == (toStr "-r and --gdb-index may not be used together").val &&
      t.diagnostics.args.gdb_index && t.optimization.args.gold && t.common.args.strip_all
  | _ => false

end DriverOptionsFinish.Controls
