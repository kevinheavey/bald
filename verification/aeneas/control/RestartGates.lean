import DynRestartSource
import Control_bald_resolve_extract
import Control_bald_resolve_extract_chosen
import Control_bald_resolve_extract_worklist

/-! The eleven Boolean contracts used by the archive restart proofs.
The compiler splits short-circuit expressions across blocks. Aeneas
recovers the decision tree, following both typed edges at every switch.
Inputs are the named live values and predicate results at these cuts. -/
open Aeneas.Control.Boolean Aeneas.Control.Data Relr.Dynamic.Restart
open Control_bald_resolve_extract Control_bald_resolve_extract_chosen
open Control_bald_resolve_extract_worklist
namespace RestartGates
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def output (pc : Nat) (place : String) (atBlock : Nat) :=
  if atBlock == pc then some (Output.place place) else none

private def branchTo (yes no : Nat) (atBlock : Nat) : Option Output :=
  if atBlock == yes then some (.value true)
  else if atBlock == no then some (.value false) else none

private def chosen (name : String) :=
  "bald_resolve_extract_chosen::{bald_resolve_extract_chosen::Chosen<'tracking>}::" ++ name

private def getCall (w : Write) (name atom : String) : Option Expr := do
  let .call callee [_] := w.value | none
  guard (callee == name)
  return .input atom

private def empty (w : Write) (atom : String) :=
  (getCall w "alloc::vec::{alloc::vec::Vec<T>}::is_empty" atom).map Expr.neg

private def unforced (w : Write) :=
  (getCall w "core::slice::{[T]}::is_empty" "forced").map Expr.neg

private def partitioned (w : Write) :=
  getCall w "bald_resolve_lazy_table::{bald_resolve_lazy_table::LazyTable}::is_partitioned" "split"

def direct : Region where
  entry := 306
  stop := output 336 "_750"
  inputs := [("_89",.input "lld"),("_633",.input "loads"),("_536",.input "providers")]
  external pc w := match pc, w.value with
    | 308,_ => empty w "groups"
    | 311,_ => empty w "reads"
    | 313,.call "core::option::{core::option::Option<T>}::is_none_or" [_,_] => some (.neg (.input "externs"))
    | 316,_ => unforced w
    | 319,_ => partitioned w
    | 326,.call "bald_performance_policy::extraction::{bald_performance_policy::extraction::ExtractionPolicy}::ordered_gnu"
        [.read "bald_performance_policy::extraction::PRODUCTION" _,_,_] => some (.input "large")
    | _,_ => none

def compact : Region where
  entry := 283
  stop := output 294 "_714"
  inputs := [("_89",.input "lld")]
  external pc w := match pc, w.value with
    | 283,.call "core::option::{core::option::Option<T>}::is_some" [_] => some (.input "globs")
    | 286,.call "bald_resolve_extract_worklist::restart_on_conflict" [] => some (.input "host")
    | 290,.call "core::option::{core::option::Option<T>}::is_some" [_] => some (.input "report")
    | _,_ => none

def small : Region where
  entry := 339
  stop := output 350 "_783"
  inputs := [("_714",.input "compact"),("_720",.input "conditional"),("_633",.input "loads")]
  external pc w := match pc with
    | 341 => partitioned w
    | 344 => unforced w
    | _ => none

def depth : Region where
  inputs := [("_1",.input "lld"),("_2",.input "compact")]
  stop := output 4 "_4"

def permission : Region where
  entry := 12
  inputs := [("_2",.input "compact"),("_4",.input "ordered")]
  stop := output 15 "_9"

def early : Region where
  inputs := [("(*_1).restart_on_conflict",.input "allowed")]
  external pc w := match pc with
    | 1 => getCall w (chosen "lld_watch") "watch"
    | 3 => getCall w (chosen "lld_conflict") "conflict"
    | 5 => getCall w (chosen "contested") "contest"
    | _ => none

def lldReplay : Region where
  entry := 378
  inputs := [("_89",.input "lld")]
  stop := branchTo 381 438
  external pc w := if pc == 379 then getCall w (chosen "lld_conflict") "conflict" else none

def gnuReplay : Region where
  entry := 438
  inputs := [("_89",.input "lld")]
  stop := branchTo 450 467
  external pc w := match pc with
    | 439 => getCall w (chosen "in_order") "scan"
    | 442 => getCall w (chosen "contested") "contest"
    | 446 => getCall w "core::slice::{[T]}::is_sorted" "sorted"
    | _ => none

def reverseLoad : Region where
  entry := 2
  inputs := [("(*_3).after_provider",.input "late")]
  stop := branchTo 6 8
  external pc w := match pc, w.value with
    | 3,.call "core::option::{core::option::Option<T>}::is_some_and" [_,_] => some (.input "back")
    | _,_ => none

def provider : Region where
  entry := 26
  stop := branchTo 32 34
  external pc w := match pc, w.value with
    | 26,.binary .ne (.move "_38" .usize) (.move "_39" .usize) => some (.input "other")
    | 29,.call "core::cmp::PartialEq::ne" [_,_] => some (.input "defined")
    | _,_ => none

def finish : Region where
  entry := 247
  inputs := [("_387",.input "released")]
  stop := branchTo 252 251
  external pc w := if pc == 247 then getCall w (chosen "needs_restart") "abort" else none

variable (r : String → Bool)

theorem direct_eq :
    (project bool_fn_select direct).map (Expr.eval r) =
    some (Source.direct (r "lld") (r "groups") (r "loads") (r "reads") (r "externs")
      (r "providers") (r "forced") (r "split") (r "large")) := by
  have tree : project bool_fn_select direct = some
    (.branch (.input "lld") (.const false)
      (.branch (.neg (.input "groups"))
        (.branch (.input "loads") (.const true)
          (.branch (.neg (.input "reads"))
            (.branch (.neg (.input "externs"))
              (.branch (.input "providers") (.const true)
                (.branch (.neg (.input "forced"))
                  (.branch (.input "split") (.input "large") (.const false))
                  (.const true))) (.const true)) (.const true))) (.const true))) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.direct] <;> grind

theorem compact_eq :
    (project bool_fn_select compact).map (Expr.eval r) =
    some (Source.compact (r "globs") (r "host") (r "lld") (r "report")) := by
  have tree : project bool_fn_select compact =
    some (.branch (.input "globs") (.const true)
      (.branch (.input "host") (.const true) (.branch (.input "lld") (.input "report") (.const false)))) :=
    by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.compact] <;> grind

theorem small_eq :
    (project bool_fn_select small).map (Expr.eval r) =
    some (Source.small (r "compact") (r "split") (r "forced") (r "conditional") (r "loads")) := by
  have tree : project bool_fn_select small = some
    (.branch (.input "compact") (.const true)
      (.branch (.input "split") (.const true)
        (.branch (.neg (.input "forced"))
          (.branch (.input "conditional") (.const true) (.input "loads")) (.const true)))) :=
    by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.small] <;> grind

theorem depth_eq : (project bool_fn_initial depth).map (Expr.eval r) =
    some (Source.depth (r "lld") (r "compact")) := by
  have tree : project bool_fn_initial depth =
    some (.branch (.input "lld") (.input "compact") (.const false)) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.depth] <;> grind

theorem permission_eq : (project bool_fn_initial permission).map (Expr.eval r) =
    some (Source.permission (r "compact") (r "ordered")) := by
  have tree : project bool_fn_initial permission =
    some (.branch (.input "compact") (.neg (.input "ordered")) (.const false)) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.permission] <;> grind

theorem early_eq : (project bool_fn_early early).map (Expr.eval r) =
    some (Source.early (r "allowed") (r "watch") (r "conflict") (r "contest")) := by
  have tree : project bool_fn_early early =
    some (.branch (.input "allowed")
      (.branch (.input "watch") (.input "conflict") (.input "contest")) (.const false)) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.early] <;> grind

theorem lldReplay_eq : (project bool_fn_select lldReplay).map (Expr.eval r) =
    some (Source.lldReplay (r "lld") (r "conflict")) := by
  have tree : project bool_fn_select lldReplay =
    some (.branch (.input "lld") (.branch (.input "conflict") (.const true) (.const false))
      (.const false)) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.lldReplay] <;> grind

theorem gnuReplay_eq : (project bool_fn_select gnuReplay).map (Expr.eval r) =
    some (Source.gnuReplay (r "lld") (r "scan") (r "contest") (r "sorted")) := by
  have tree : project bool_fn_select gnuReplay =
    some (.branch (.input "lld") (.const false) (.branch (.input "scan") (.const false)
      (.branch (.input "contest") (.const true)
        (.branch (.input "sorted") (.const false) (.const true))))) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.gnuReplay] <;> grind

theorem reverseLoad_eq : (project bool_fn_pick reverseLoad).map (Expr.eval r) =
    some (Source.reverseLoad (r "late") (r "back")) := by
  have tree : project bool_fn_pick reverseLoad =
    some (.branch (.input "late") (.const true)
      (.branch (.input "back") (.const true) (.const false))) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.reverseLoad] <;> grind

theorem provider_eq : (project bool_fn_pick provider).map (Expr.eval r) =
    some (Source.provider (r "other") (r "defined")) := by
  have tree : project bool_fn_pick provider =
    some (.branch (.input "other") (.const true)
      (.branch (.input "defined") (.const true) (.const false))) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.provider] <;> grind

theorem finish_eq : (project bool_fn_drain finish).map (Expr.eval r) =
    some (Source.finish (r "abort") (r "released")) := by
  have tree : project bool_fn_drain finish =
    some (.branch (.input "abort") (.const true)
      (.branch (.input "released") (.const false) (.const true))) := by decide +kernel
  rw [tree]
  simp [Expr.eval,Source.finish] <;> grind

#print axioms direct_eq
#print axioms compact_eq
#print axioms small_eq
#print axioms depth_eq
#print axioms permission_eq
#print axioms early_eq
#print axioms lldReplay_eq
#print axioms gnuReplay_eq
#print axioms reverseLoad_eq
#print axioms provider_eq
#print axioms finish_eq

end RestartGates
