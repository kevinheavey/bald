import DriverPcFinalBinFlow
import DriverPcMetadata
import Control_bald_layout_bin_serial
import Control_bald_layout_bin_names
import Control_bald_layout_bin

/-! Serial field correspondence at the two ends of the prefix.
The file classifiers and prefix mutations are outside this certificate.
Use the same raw property-input projection as DriverPcMetadata.interval.
Check the serial None arm producing the plan vector, the staging of
BinCore, and the actual bin_finish entry and tail operands. -/
namespace DriverPcLast
open DriverPcFinalBin DriverPcMetadata
open Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_bin_serial Control_bald_layout_bin_names Control_bald_layout_bin

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def planRows : Path :=
  [(81,[]),(82,[⟨"_170",.call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩])]

def plans (scripted : Bool) : Option (List Unit) := do
  guard (verify (book fn_serial) data_fn_serial (some 105) planRows 81 [opt "_25" scripted])
  pure []

theorem emptyPlans : plans false = some [] ∧ plans true = none := by
  simp only [plans,fn_serial,book_append]
  decide +kernel

/-- The promoted byte literal is opaque to the control backend.
driver_pc_metadata.py checks the literal. Its equality test here is
the one used in the raw-name projection. -/
def propertyRows : Path :=
  [(0,[⟨"_2", .other "&_1"⟩,
    ⟨"_4", .use (.read "bald_layout_bin_names::is_gnu_property_section::{promoted_const}<'14>" .other)⟩,
    ⟨"_3", .other "&(*_4)"⟩,
    ⟨"_0", .call "core::cmp::impls::{impl core::cmp::PartialEq<&'_0 B> for &'_1 A}::eq" (moves [2,3])⟩]),
   (1,[])]

def propertyInputs : Option (List (List Nat)) := do
  guard (accepts fn_property data_fn_property propertyRows 0 [])
  pure (matchesAny [".note.gnu.property"])

theorem properties : propertyInputs = some [] := by
  have path : accepts fn_property data_fn_property propertyRows 0 [] = true := by decide +kernel
  rw [propertyInputs,path,noInputs.1]
  rfl

def packed (t : Table) (idx : Nat) : Option Arg := do
  let .construct _ none fields ← Data.at? t 107 "_216" | none
  fields[idx]?

/-- Entries and exits only. The placement_candidates vector is
constructed between the moves of outsecs and placements. -/
def wires : Bool :=
  let s := data_fn_serial
  let t := data_fn_bin_finish
  decide (Data.at? s 13 "_25" = some (.use (.copy "_5.script" .other))) &&
  decide (Data.at? s 21 "_42" = some (.call "alloc::vec::{alloc::vec::Vec<T>}::new" [])) &&
  decide (Data.at? s 105 "_217" = some (mv 33)) &&
  decide (Data.at? s 107 "_222" = some (mv 54)) &&
  decide (Data.at? s 107 "_223" = some (mv 170)) &&
  decide (Data.at? s 107 "_225" = some (mv 42)) &&
  decide (packed s 0 = some (.move "_217" .other)) &&
  decide (packed s 1 = some (.move "_222" .other)) &&
  decide (packed s 3 = some (.move "_223" .other)) &&
  decide (packed s 5 = some (.move "_225" .other)) &&
  decide (Data.at? t 0 "_8" = some (.use (.copy "_2.objects.0" .other))) &&
  decide (Data.at? t 0 "_13" = some (.use (.copy "_2.finish_options" .other))) &&
  decide (Data.at? t 0 "_15" = some (.use (.move "_3.outsecs" .other))) &&
  decide (Data.at? t 0 "_16" = some (.use (.move "_3.placements" .other))) &&
  decide (Data.at? t 0 "_18" = some (.use (.move "_3.script_plans" .other))) &&
  decide (Data.at? t 0 "_20" = some (.use (.move "_3.property_inputs" .other))) &&
  decide (Data.at? t 0 "_29" = some (.use (.copy "_13.relocatable" .bool))) &&
  decide (Data.at? t 1 "_32" = some (.use (.copy "_13.build_id" .other)))

theorem wired : wires = true := by decide +kernel

#print axioms emptyPlans
#print axioms properties
#print axioms wired
end DriverPcLast
