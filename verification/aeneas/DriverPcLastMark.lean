import DriverPcFinalBinRows

/-! Anchor DriverPcMetadataMir's stable bb604–606 at the same constructor
and call in the nightly operand table. The locals are compiler-specific.
Normal completion of calls and drops and correspondence of the values
at the constructor remain external to this control and operand check. -/
namespace DriverPcLast
open Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_bin DriverPcFinalBin

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- MetadataLayout in declaration order. The landing-pad copy is staged
fourth but supplied last. Package and RISC-V attributes have the same
Rust type, so distinguishing their sources requires checking the moves. -/
private def metadataRow (pkg attrs : Nat) : List Write :=
  [⟨"_1378", mv 1335⟩, ⟨"_1379", mv pkg⟩, ⟨"_1380", mv 1365⟩,
   ⟨"_1381", .use (.copy "_1252" .bool)⟩, ⟨"_1382", mv 1256⟩, ⟨"_1383", mv attrs⟩,
   ⟨"_1384", .use (.copy "_987" .other)⟩, ⟨"_1385", mv 1313⟩,
   ⟨"_1377", .construct "bald_layout_types::MetadataLayout" none
     (moves [1378,1379,1380,1382,1383,1384,1385] ++ [.move "_1381" .bool])⟩]

/-- Stable _948 corresponds to nightly _1377. The stable arguments
(_8, _956, _957, _959) are the files, metadata, mutable script plans
and mutable output sections. Follow both DerefMut calls through the
two-phase reborrows. The intervening four drops have no writes. -/
def markRows : Path :=
  [(1022,metadataRow 1348 1046),
   (1023,[]),(1024,[]),(1025,[]),(1026,[]),
   (1027,[⟨"_1387", .other "&(*_8) with_metadata(read _8.metadata)"⟩,
     ⟨"_1389", .other "&_1377"⟩,
     ⟨"_1388", .other "&(*_1389)"⟩,
     ⟨"_1393", .other "&mut _18"⟩,
     ⟨"_1392", .other "&mut (*_1393)"⟩,
     ⟨"_1391", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
       (moves [1392])⟩]),
   (1028,[⟨"_1390", .other "&two-phase-mut (*_1391) with_metadata(read _1391.metadata)"⟩,
     ⟨"_1397", .other "&mut _15.secs"⟩,
     ⟨"_1396", .other "&mut (*_1397)"⟩,
     ⟨"_1395", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
       (moves [1396])⟩]),
   (1029,[⟨"_1394", .other "&two-phase-mut (*_1395) with_metadata(read _1395.metadata)"⟩,
     ⟨"_1386", .call "bald_layout_bin_names::mark_metadata_storage" (moves [1387,1388,1390,1394])⟩])]

theorem markPath :
    verify (book fn_bin_finish) data_fn_bin_finish (some 1030) markRows 1022 [] = true := by
  simp only [fn_bin_finish,book_append]
  decide +kernel

theorem markOverlap : markRows.getLast? = tailRows.head? := by rfl

/-- Check the uninterrupted path to the return with the call occurring once. -/
theorem markThroughReturn :
    accepts fn_bin_finish data_fn_bin_finish (markRows.dropLast ++ tailRows) 1022
      (choices false false) = true := by
  simp only [accepts,fn_bin_finish,book_append]
  decide +kernel

/-- Mutate only the two same-typed moves. The call and CFG are unchanged. -/
theorem markMutation :
    verify (book fn_bin_finish) (data_fn_bin_finish.withRow 1022 (metadataRow 1046 1348))
      (some 1030) markRows 1022 [] = false := by
  simp only [fn_bin_finish,book_append]
  decide +kernel

#print axioms markPath
#print axioms markOverlap
#print axioms markThroughReturn
#print axioms markMutation
end DriverPcLast
