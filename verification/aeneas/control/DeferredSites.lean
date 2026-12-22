import Aeneas.Control.Boolean
import Control_bald_layout_shape
import DynScanMir
import Operands

/-! The deferred TLS check reads per-file consumed sites. The caller
supplies the result of matching the symbol, membership of the site in
that file's list, and the final emptiness of the diagnostic locations. -/
open Aeneas.Control.Boolean Aeneas.Control.Data Control_bald_layout_shape
open Relr.Dynamic.Scan
namespace DeferredSites
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def operands (t : Table) : Bool := Id.run do
  -- Link the selected callback to the and_then on scans.get(file).
  let some (.construct ty none []) := at? t 51 "_57" | return false
  let stem := String.ofList (ty.toList.takeWhile (· != '<'))
  let [_,(name,_)] := Control_bald_layout_shape.programs | return false
  unless Observe.callsOnce stem name do return false
  let some (.call _ [_,_,.constant asSlice]) := at? t 53 "_52" | return false
  unless "const alloc::vec::{alloc::vec::Vec<T>}::as_slice<".toList.isPrefixOf asSlice.toList do return false
  let some (.construct _ (some 1) [.move "_108" .other]) := at? t 80 "_107" | return false
  return Observe.writes data_fn_consumed [
    (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.other "&(*_3).consumed_deferred"),
    (0,"_0",.call "core::option::{core::option::Option<T>}::as_deref" [.move "_4" .other])] &&
    Observe.writes t [
      (50,"_55",.other "&(*_5) with_metadata(read _5.metadata)"),
      (50,"_56",.use (.copy "_42" .usize)),
      (50,"_54",.call "core::slice::{[T]}::get" [.move "_55" .other,.move "_56" .usize]),
      (51,"_53",.call "core::option::{core::option::Option<T>}::and_then"
        [.move "_54" .other,.move "_57" .other]),
      (53,"_52",.call "core::option::{core::option::Option<T>}::map_or"
        [.move "_53" .other,.move "_58" .other,.constant asSlice]),
      (80,"_99",.other "&_100"),(80,"_109",.other "&_24"),
      (80,"_108",.other "&(*_109)"),(80,"_106",.other "&_107"),
      (80,"_98",.call "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq"
        [.move "_99" .other,.move "_106" .other]),
      (82,"_111",.other "&(*_52) with_metadata(read _52.metadata)"),
      (82,"_115",.use (.copy "_70" .usize)),(82,"_116",.use (.copy "_94.r_offset" .u64)),
      (82,"_114",.construct "()<usize, u64>" none [.move "_115" .usize,.move "_116" .u64]),
      (82,"_113",.other "&_114"),(82,"_112",.other "&(*_113)"),
      (82,"_110",.call "core::slice::{[T]}::contains" [.move "_111" .other,.move "_112" .other]),
      (85,"_118",.other "&two-phase-mut _33"),(85,"_120",.use (.copy "_42" .usize)),
      (85,"_121",.use (.copy "_70" .usize)),(85,"_122",.use (.copy "_94.r_offset" .u64)),
      (85,"_119",.construct "()<usize, usize, u64>" none
        [.move "_120" .usize,.move "_121" .usize,.move "_122" .u64]),
      (85,"_117",.call "bald_undefined_references::{bald_undefined_references::Locations}::push"
        [.move "_118" .other,.move "_119" .other,.int .usize 3]),
      (23,"_124",.other "&_33.0"),
      (23,"_123",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_124" .other]),
      (33,"_135",.call "bald_args_diagnostics::{bald_args_diagnostics::Diagnostics}::warn"
        [.move "_136" .other,.move "_137" .other]),
      (35,"_153",.construct "bald_resolve_types::Definition" (some 4) []),
      (35,"_155",.other "&mut (*_3).globals"),(35,"_157",.use (.copy "_24" .other)),
      (35,"_156",.call "bald_input_types::{bald_input_types::GlobalId}::index" [.move "_157" .other]),
      (36,"_154",.call "alloc::vec::{impl core::ops::index::IndexMut<I, Clause0_Output> for alloc::vec::Vec<T>}::index_mut"
        [.move "_155" .other,.move "_156" .usize]),
      (37,"(*_154).2",.use (.move "_153" .other))]

def record : Region where
  entry := 80
  stop pc := if pc == 85 then some (.value true) else if pc == 88 then some (.value false) else none
  external pc w := match pc,w.place with
    | 80,"_98" => some (.input "same")
    | 82,"_110" => some (.input "consumed")
    | _,_ => none

def report : Region where
  entry := 23
  stop pc := if pc == 33 then some (.value true) else if pc == 25 then some (.value false) else none
  external pc w := if pc == 23 && w.place == "_123" then some (.input "empty") else none

def recover (r : Region) : Option Expr := do
  guard (operands data_fn_settle)
  guard ([33,34,35,36,37].all fun pc => bool_fn_settle.edge? pc == some (.jump (pc+1)))
  project bool_fn_settle r

theorem record_eq (same consumed : Bool) :
    (recover record).map (Expr.eval (fun s => if s == "same" then same else consumed)) =
      some (Mir.surviving same consumed) := by
  have tree : recover record = some (.branch (.input "same")
      (.branch (.input "consumed") (.const false) (.const true)) (.const false)) := by decide +kernel
  rw [tree]
  cases same <;> cases consumed <;> rfl

theorem report_eq (empty : Bool) :
    (recover report).map (Expr.eval (fun _ => empty)) = some (Mir.warnDeferred empty) := by
  have tree : recover report = some
      (.branch (.input "empty") (.const false) (.const true)) := by decide +kernel
  rw [tree]
  cases empty <;> rfl

#print axioms record_eq
#print axioms report_eq
end DeferredSites
