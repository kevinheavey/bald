import Batteries.Tactic.OpenPrivate
import Control_bald_layout_dyn
import Control_bald_aarch64_pauth_got
import Control_bald_layout_dyn_inputs

/-! Normal MIR observations. In particular, stopping at the selection arm
does not say whether selection would ultimately enable metadata. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Data Boolean Control_bald_layout_dyn
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def observed (tree : Option Expr) (env : String → Bool) :=
  tree.map (Expr.eval env)

def pic := project bool_fn_shape {
  inputs := [("_16.pie", .input "pie"), ("_16.shared", .input "shared")]
  stop := fun pc => if pc == 3 then some (.place "_20") else none }

def metadataRegion : Region := {
  entry := 51
  inputs := [("_75", .input "records"), ("_103", .input "got"),
    ("_16.pie_loader", .input "loader"), ("_16.force_dynamic", .input "force"),
    ("_20", .input "pic")]
  external := fun _ w => match w.value with
    | .call "core::slice::{[T]}::is_empty" [.move "_123" .other] => some (.input "empty")
    | _ => none
  stop := fun pc => match pc with
    | 60 => some (.value true)
    | 62 | 63 => some (.value false)
    | _ => none }

def bypass := project bool_fn_shape metadataRegion

theorem branch (e : String → Bool) (x y z : Expr) :
    Expr.eval e (.branch x y z) =
      (x.eval e && y.eval e || !x.eval e && z.eval e) := by
  rw [Expr.eval]
  by_cases h : x.eval e = true <;> simp [h]

theorem position (e : String → Bool) :
    observed pic e = some (e "pie" || e "shared") := by
  have tree : pic = some (.branch (.input "pie") (.const true) (.input "shared")) := by decide +kernel
  simp only [observed,tree,Option.map_some,branch]
  simp only [Expr.eval]
  cases e "pie" <;> rfl

def test (x : String) (yes no : Expr) := Expr.branch (.input x) yes no

theorem decision (e : String → Bool) :
    observed bypass e = some (!(e "records" || e "got" || e "loader" || e "force" || e "pic") &&
      e "empty") := by
  let reject := Expr.branch (.const true) (.const false) (test "empty" (.const true) (.const false))
  have tree : bypass = some (test "records" reject (test "got" reject (test "loader" reject
      (test "force" reject (test "pic" (.const false) (test "empty" (.const true) (.const false))))))) :=
    by decide +kernel
  rw [observed,tree]
  simp only [Option.map_some,test,reject,branch]
  simp only [Expr.eval]
  cases e "records" <;> cases e "got" <;> cases e "loader" <;> cases e "force" <;>
    cases e "pic" <;> cases e "empty" <;> rfl

def variant (p : Program) (pc : Nat) (src tag : String) : Option Nat := do
  let some b ← p[pc]? | none
  let .switch (.variant x) arms other := b.exit | none
  guard (x == src)
  (arms.lookup tag).or other

def noneTag := "core::option::Option::None"

open private Control_bald_layout_dyn.blocks0_1 from Control_bald_layout_dyn
theorem noSites :
    variant Control_bald_layout_dyn.blocks0_1 9 "_76" noneTag = some 46 ∧
    at? data_fn_shape 46 "_75" = some (.use (.bool false)) := by decide +kernel

#print axioms position
#print axioms decision
#print axioms noSites
end LinkReference.Equivalence.DriverNoDynamicInfo
