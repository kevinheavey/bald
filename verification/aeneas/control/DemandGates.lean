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
  external pc w := if pc == 213 && w.place == "_359" then some (.input "changed") else none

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
    (211,"_357",.use (.copy "(_354 as variant core::option::Option::Some)._0.0" .other)),
    (211,"_358",.use (.copy "(_354 as variant core::option::Option::Some)._0.1" .other)),
    (211,"_362",.other "&_343"),(211,"_363",.other "&(*_357)"),
    (211,"_361",.call "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get"
      [.move "_362" .other,.move "_363" .other]),
    (213,"_365",.other "&(*_358)"),
    (213,"_359",.call "core::option::{core::option::Option<T>}::is_none_or"
      [.move "_360" .other,.move "_364" .other]),
    (215,"_367",.other "&two-phase-mut _348"),(215,"_369",.other "&(*_357)"),
    (215,"_368",.call "alloc::vec::{impl core::clone::Clone for alloc::vec::Vec<T>}::clone"
      [.move "_369" .other]),
    (216,"_366",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_367" .other,.move "_368" .other])])
  let some (.call "core::option::{core::option::Option<T>}::and_then"
    [.move "_361" .other,.constant method]) := at? data_fn_planPatch 212 "_360" | none
  guard ("const core::option::{core::option::Option<T>}::as_ref<".isPrefixOf method)
  let some (.construct name none [.move "_365" .other]) := at? data_fn_planPatch 213 "_364" | none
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
  external pc w := if pc == 182 && w.place == "_331" then some (.input "x86") else none

def scan : Option Expr := do
  guard (Observe.writes data_fn_planPatch [
    (181,"_330",.use (.copy "(*_5).size_relocations" .bool)),
    (187,"_347",.other "&_337"),(187,"_346",.other "&(*_347)"),
    (187,"_343",.call "bald_elf_replace_image::{bald_elf_replace_image::Image<'a>}::globals"
      [.move "_344" .other,.move "_345" .other,.move "_346" .other]),
    (194,"_371",.other "&_348"),
    (194,"_370",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_371" .other]),
    (290,"_485",.use (.copy "(*_5).size_relocations" .bool)),
    (290,"_470",.call "bald_elf_replace::apply::apply"
      [.move "_471" .other,.move "_472" .other,.move "_473" .other,.move "_475" .other,
       .move "_479" .other,.move "_481" .other,.move "_483" .other,.move "_485" .bool,.move "_486" .other])])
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
    (482,"_269",.use (.copy "_8" .bool)),
    (486,"_273",.use (.bool true)),(487,"_273",.use (.bool false))])
  guard (g.edge? 486 == some (.jump 488) && g.edge? 487 == some (.jump 488) &&
    g.edge? 488 == some (.branch (.move "_273" .bool) 489 493))
  -- The scalar arms of bb485 are checked separately in DemandPaths.
  guard (g.edge? 485 == some .other)
  let tree ← project g {
    entry := 482
    inputs := [("_8",.input "flag")]
    stop pc := if pc == 485 then some (.value true) else if pc == 493 then some (.value false) else none
    external pc w := if pc == 483 && w.place == "_270" then some (.input "x86") else none }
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
