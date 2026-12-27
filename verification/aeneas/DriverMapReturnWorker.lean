import Control_bald_output_populate_write
import Control_bald_output_policy

/-!
Use scripts/aeneas-control.sh as in DriverMapExtract, also selecting
-p bald-output-populate-write -p bald-output-policy in frontend.
Run control_program for each additional crate with these selectors:

    output-populate-write +newMap PopulatingMap}::new
    output-populate-write +bytes PopulatingMap}::bytes_mut
    output-policy +populate OutputPolicy}::populate_output
-/
namespace DriverMapReturn
open Aeneas.Control Aeneas.Control.Data
open Control_bald_output_populate_write Control_bald_output_policy

private def exits (p : Program) (pcs : List Nat) :=
  pcs.map fun i => (p[i]?.join).map Block.exit

/-- Extract the comparison reached for streaming_write=false. The
production field value (output.rs) is an external constant. -/
def populateComparison : Option Bin := do
  guard (data_fn_populate.row? 0 == some [⟨"_4", .use (.copy "_3" .bool)⟩])
  let some (.switch (.value "move _4") arms none) := (fn_populate[0]?.join).map Block.exit
    | none
  let pc ← arms.lookup "false"
  let [⟨"_5", .use (.copy "_2" .u64)⟩, ⟨"_6", .use (.copy "_1.populate_min_bytes" .u64)⟩,
       ⟨"_0", .binary op (.move "_5" .u64) (.move "_6" .u64)⟩] ← data_fn_populate.row? pc | none
  guard (exits fn_populate [pc,3] == [some (.jump 3), some .ret])
  guard (data_fn_populate.row? 3 == some [])
  return op

theorem production : populateComparison = some .ge := by decide +kernel

/-- Decode the worker tag in the returned struct. Require the original
map argument and the original len argument in the other two fields. -/
def newWithoutPlan : Option Bool := do
  guard (data_fn_newMap.row? 0 == some [])
  let some (.switch (.variant "_3") arms fallback) := (fn_newMap[0]?.join).map Block.exit
    | none
  let pc ← arms.lookup "core::option::Option::None" <|> fallback
  let [⟨"_10", .construct "core::option::Option<bald_output_populate_write::Worker>" (some tag) []⟩,
       ⟨"_11", .use (.move "_1" .other)⟩, ⟨"_12", .use (.copy "_2" .usize)⟩,
       ⟨"_0", .construct "bald_output_populate_write::PopulatingMap" none
          [.move "_10" .other, .move "_11" .other, .move "_12" .usize]⟩] ← data_fn_newMap.row? pc
    | none
  guard (exits fn_newMap [pc,16,17,18,19] ==
    [some (.jump 16), some (.jump 17), some (.jump 18), some (.jump 19), some .ret])
  guard ([16,17,18,19].all fun i => data_fn_newMap.row? i == some [])
  return tag != 0

theorem worker : newWithoutPlan = some false := by decide +kernel

/-- Check the writer-facing mutable view down to the RangeTo operand.
The slice operations use the usual deref_mut and index_mut contracts. -/
def writerView : Bool :=
  exits fn_bytes [0,1,2] == [some (.jump 1), some (.jump 2), some .ret] &&
  data_fn_bytes.row? 0 == some [
    ⟨"_7", .other "&mut (*_1).map"⟩,
    ⟨"_6", .call "memmap2::{impl core::ops::deref::DerefMut<[u8]> for memmap2::MmapMut}::deref_mut"
      [.move "_7" .other]⟩] &&
  data_fn_bytes.row? 1 == some [
    ⟨"_5", .other "&mut (*_6) with_metadata(read _6.metadata)"⟩,
    ⟨"_9", .use (.copy "(*_1).len" .usize)⟩,
    ⟨"_8", .construct "core::ops::range::RangeTo<usize>" none [.move "_9" .usize]⟩,
    ⟨"_4", .call "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut"
      [.move "_5" .other, .move "_8" .other]⟩] &&
  data_fn_bytes.row? 2 == some [
    ⟨"_3", .other "&mut (*_4) with_metadata(read _4.metadata)"⟩,
    ⟨"_2", .other "&mut (*_3) with_metadata(read _3.metadata)"⟩,
    ⟨"_0", .other "&mut (*_2) with_metadata(read _2.metadata)"⟩]

theorem prefixView : writerView = true := by decide +kernel

#print axioms production
#print axioms worker
#print axioms prefixView
end DriverMapReturn
