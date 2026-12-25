import Aeneas.Control.Boolean
import Control_bald_elf_replace
import LinkDemandMir
import Operands

/-! Project the decision to enqueue a SIZE dependency and the guard on
new sites. The machine comparison, image lookup and set membership are
external inputs. Equality on the two u64 fields is exact. -/
namespace DemandGates
open Aeneas.Control.Boolean Aeneas.Control.Data Control_bald_elf_replace
open LinkDemand

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def enqueue : Region where
  entry := 211
  stop pc := if pc == 216 then some (.value true) else if pc == 221 then some (.value false) else none
  external pc w := if pc == 213 && w.place == "_377" then some (.input "changed") else none

def row : Option Expr := do
  guard (Observe.writes data_fn_sizeChanged [
    (0,"_3",.use (.move "_2.0" .other)),
    (0,"_4",.use (.copy "(*_3).size" .u64)),
    (0,"_5",.use (.copy "(*_1._0).size" .u64)),
    (0,"_0",.binary .ne (.move "_4" .u64) (.move "_5" .u64))])
  guard (Observe.writes data_fn_sizePending [
    (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.other "&(*_3).0"),
    (0,"_6",.other "&(*(*_1)._0)"),(0,"_7",.other "&(*(*_4))"),
    (0,"_5",.call "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains"
      [.move "_6" .other,.move "_7" .other]),(1,"_0",.not (.move "_5" .bool))])
  guard (Observe.writes data_fn_planPatch [
    (211,"_375",.use (.copy "(_372 as variant core::option::Option::Some)._0.0" .other)),
    (211,"_376",.use (.copy "(_372 as variant core::option::Option::Some)._0.1" .other)),
    (211,"_380",.other "&_361"),(211,"_381",.other "&(*_375)"),
    (211,"_379",.call "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get"
      [.move "_380" .other,.move "_381" .other]),
    (213,"_383",.other "&(*_376)"),
    (213,"_377",.call "core::option::{core::option::Option<T>}::is_none_or"
      [.move "_378" .other,.move "_382" .other]),
    (215,"_385",.other "&two-phase-mut _366"),(215,"_387",.other "&(*_375)"),
    (215,"_386",.call "alloc::vec::{impl core::clone::Clone for alloc::vec::Vec<T>}::clone"
      [.move "_387" .other]),
    (216,"_384",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_385" .other,.move "_386" .other])])
  let some (.call "core::option::{core::option::Option<T>}::and_then"
    [.move "_379" .other,.constant method]) := at? data_fn_planPatch 212 "_378" | none
  guard ("const core::option::{core::option::Option<T>}::as_ref<".isPrefixOf method)
  let some (.construct name none [.move "_383" .other]) := at? data_fn_planPatch 213 "_382" | none
  let stem := String.ofList (name.toList.takeWhile (· != '<'))
  let some (id,_) := programs[4]? | none
  guard (Observe.callsOnce stem id)
  project bool_fn_planPatch enqueue

theorem resized_eq (old : Option Nat) (size : Nat) :
    row.map (Expr.eval fun _ => old.all (fun n => n != size)) = some (Mir.resized old size) := by
  have recovered : row = some (.branch (.input "changed") (.const true) (.const false)) := by
    decide +kernel
  rw [recovered]
  cases old <;> simp [Expr.eval,Mir.resized, bne_iff_ne]

def checkFlag : Region where
  entry := 181
  inputs := [("(*_5).size_relocations",.input "flag")]
  stop pc := if pc == 184 then some (.value true) else if pc == 229 then some (.value false) else none
  external pc w := if pc == 182 && w.place == "_349" then some (.input "x86") else none

def scan : Option Expr := do
  guard (Observe.writes data_fn_planPatch [
    (181,"_348",.use (.copy "(*_5).size_relocations" .bool)),
    (187,"_365",.other "&_355"),(187,"_364",.other "&(*_365)"),
    (187,"_361",.call "bald_elf_replace_image::{bald_elf_replace_image::Image<'a>}::globals"
      [.move "_362" .other,.move "_363" .other,.move "_364" .other]),
    (194,"_389",.other "&_366"),
    (194,"_388",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_389" .other]),
    (295,"_515",.use (.copy "(*_5).size_relocations" .bool)),
    (295,"_500",.call "bald_elf_replace::apply::apply"
      [.move "_501" .other,.move "_502" .other,.move "_503" .other,.move "_505" .other,
       .move "_509" .other,.move "_511" .other,.move "_513" .other,.move "_515" .bool,.move "_516" .other,.move "_517" .other])])
  project bool_fn_planPatch checkFlag

theorem scan_eq (flag x86 : Bool) :
    scan.map (Expr.eval fun k => if k == "flag" then flag else x86) = some (flag && x86) := by
  have tree : scan = some (.branch (.input "flag")
      (.branch (.input "x86") (.const true) (.const false)) (.const false)) := by decide +kernel
  rw [tree]
  cases flag <;> cases x86 <;> rfl

def refusal : Option Expr := do
  let g := bool_fn_applyFields
  guard (Observe.writes data_fn_applyFields [
    (492,"_288",.use (.copy "_8" .bool)),
    (496,"_292",.use (.bool true)),(497,"_292",.use (.bool false))])
  guard (g.edge? 496 == some (.jump 498) && g.edge? 497 == some (.jump 498) &&
    g.edge? 498 == some (.branch (.move "_292" .bool) 499 503))
  -- The scalar arms of bb485 are checked separately in DemandPaths.
  guard (g.edge? 495 == some .other)
  let tree ← project g {
    entry := 492
    inputs := [("_8",.input "flag")]
    stop pc := if pc == 495 then some (.value true) else if pc == 503 then some (.value false) else none
    external pc w := if pc == 493 && w.place == "_289" then some (.input "x86") else none }
  return .conj tree (.disj (.input "32") (.input "33"))

theorem first_eq (flag x86 : Bool) (kind : Nat) :
    refusal.map (Expr.eval fun k => match k with
      | "flag" => flag | "x86" => x86 | "32" => kind == 32 | _ => kind == 33) =
      some (Mir.firstSize flag x86 kind) := by
  have tree : refusal = some (.conj (.branch (.input "flag") (.const false)
      (.branch (.input "x86") (.const true) (.const false))) (.disj (.input "32") (.input "33"))) := by
    decide +kernel
  rw [tree]
  cases flag <;> cases x86 <;> rfl

#print axioms resized_eq
#print axioms scan_eq
#print axioms first_eq
end DemandGates
