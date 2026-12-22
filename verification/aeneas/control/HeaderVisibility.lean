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

-- Check that the selected callback and promoted constant belong together,
-- even if adding another closure in prepare changes both paths.
def linked (caller callback : Table) : Bool := Id.run do
  let some (.construct ty none _) := at? caller 349 "_578" | return false
  let some (.use (.read name .other)) := at? callback 3 "_9" | return false
  let stem := String.ofList (ty.toList.takeWhile (· != '<'))
  let promoted := stem ++ "::{promoted_const}"
  let names := Control_bald_layout_assign_sections.programs.map Prod.fst
  return names.contains promoted && (promoted ++ "<").toList.isPrefixOf name.toList &&
    names.any (Observe.callsOnce stem) &&
    Observe.writes caller [
      (349,"_579",.other "&(*_7.image)"),(349,"_580",.other "&_7.lld"),
      (349,"_578",.construct ty none [.move "_579" .other,.move "_580" .other]),
      (349,"_562",.call "core::option::{core::option::Option<T>}::filter"
        [.move "_563" .other,.move "_578" .other]),
      (350,"_583",.other "&_562"),
      (350,"_582",.call "core::option::{core::option::Option<T>}::is_some" [.move "_583" .other]),
      (351,"_584",.use (.copy "_7.lld" .bool)),
      (351,"_585",.use (.copy "(*_7.image).magic" .other)),
      (351,"_586",.use (.copy "(*_7.image).headerless" .bool)),
      (351,"_581",.call "bald_layout_segments::has_phdr_header"
        [.move "_582" .bool,.move "_584" .bool,.move "_585" .other,.move "_586" .bool])] &&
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
