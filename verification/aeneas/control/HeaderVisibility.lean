import Aeneas.Control.Boolean
import Control_bald_layout_assign_sections
import DynHeadersRust
import Operands

/-! Connect the interpreter filter to the header-count model. The inputs are
the presence of an interpreter, the two captured flags and the result of
comparing the image magic with the selected NMagic constant. -/
open Aeneas.Control.Boolean Aeneas.Control.Data Control_bald_layout_assign_sections
open Relr.Dynamic.Headers

namespace HeaderVisibility
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def containsPath (path : List Char) : List Char → Bool
  | [] => false
  | c :: cs => path.isPrefixOf (c :: cs) || containsPath path cs

-- Check that the selected callback and promoted constant belong together,
-- even if adding another closure in prepare changes both paths.
def linked (caller callback : Table) : Bool := Id.run do
  let some (.construct ty none _) := at? caller 339 "_561" | return false
  let some (.use (.read name .other)) := at? callback 3 "_9" | return false
  let stem := String.ofList (ty.toList.takeWhile (· != '<'))
  let promoted := stem ++ "::{promoted_const}"
  let names := Control_bald_layout_assign_sections.programs.map Prod.fst
  return names.contains promoted && (promoted ++ "<").toList.isPrefixOf name.toList &&
    names.any (fun n => "::call_once".toList.isSuffixOf n.toList &&
      containsPath (" for " ++ stem ++ "<").toList n.toList) &&
    Observe.writes caller [
      (339,"_562",.other "&(*_7.image)"),(339,"_563",.other "&_7.lld"),
      (339,"_561",.construct ty none [.move "_562" .other,.move "_563" .other]),
      (339,"_545",.call "core::option::{core::option::Option<T>}::filter"
        [.move "_546" .other,.move "_561" .other]),
      (340,"_566",.other "&_545"),
      (340,"_565",.call "core::option::{core::option::Option<T>}::is_some" [.move "_566" .other]),
      (341,"_567",.use (.copy "_7.lld" .bool)),
      (341,"_568",.use (.copy "(*_7.image).magic" .other)),
      (341,"_569",.use (.copy "(*_7.image).headerless" .bool)),
      (341,"_564",.call "bald_layout_segments::has_phdr_header"
        [.move "_565" .bool,.move "_567" .bool,.move "_568" .other,.move "_569" .bool])] &&
    Observe.writes callback [
      (3,"_7",.other "&(*_1._0).magic"),(3,"_8",.other "&(*_9)"),
      (3,"_5",.call "bald_args_elf::{impl core::cmp::PartialEq<bald_args_elf::Magic> for bald_args_elf::Magic}::eq"
        [.move "_7" .other,.move "_8" .other])] &&
    Observe.writes data_fn_nmagic [
      (0,"_1",.construct "bald_args_elf::Magic" (some 1) []),(0,"_0",.other "&_1")]

def region : Region where
  inputs := [("(*_1._1)",.input "lld"),("(*_1._0).headerless",.input "headerless")]
  external pc w := if pc == 3 && w.place == "_5" then some (.input "nmagic") else none

def recover : Option Expr := do
  guard (linked data_fn_prepare data_fn_filterInterp)
  project bool_fn_filterInterp region

private def flags (f : Features) : String → Bool
  | "lld" => f.lld
  | "headerless" => f.headerless
  | "nmagic" => f.nmagic
  | _ => false

def filtered (f : Features) :=
  recover.map (fun e => f.interp && e.eval (flags f))

theorem interpreter_eq (f : Features) : filtered f = some (interpreter f) := by
  unfold filtered
  have tree : recover = some (.branch (.input "lld")
      (.branch (.input "headerless") (.neg (.const true)) (.neg (.input "nmagic")))
      (.const true)) := by decide +kernel
  rw [tree]
  simp [interpreter, Expr.eval, flags] <;> grind

#print axioms interpreter_eq
end HeaderVisibility
