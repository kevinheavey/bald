import DriverPcMetadataProperties
import DriverPcMetadataStorage

/-! Normal successors of bald_layout_bin::bin_finish, starting after
commons. driver_pc_metadata.py checks the generated part against both
MIRs. None stops the projection at an unhandled branch. A requested
build ID stops at the call that takes mutable access to the hosts.
The other exit is immediately after mark_metadata_storage. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
namespace DriverPcMetadata
open DriverPcMetadataStorage

abbrev Rows := List (Slice Placement)

/-- Fields of BinFinishOptions read on the x86-64 path. Option payloads
are erased where the checked path requires absence. -/
structure Site where
  relocatable : Bool
  lld : Bool
  scripted : Bool
  buildId : Bool
  orphan : Nat
  package : Bool
  memtagMode : Bool
  cet : Properties.Cet
  stack : Nat
  sealSet : Bool
  donors : Nat

/-- MetadataLayout projected to presence, plus the landing pad flag. -/
structure Metadata where
  buildId : Bool
  package : Bool
  memtag : Bool
  property : Bool
  attributes : Bool
  arm : Bool
  sframe : Bool
  landing : Bool
  deriving DecidableEq

inductive Exit where
  | buildId (out : OutSecs) (rows : Rows)
  | marked (out : OutSecs) (rows : Rows) (hosted : List Std.U32) (metadata : Metadata)

-- Begin normal MIR
def binFinish (site : Site) (machines : List Nat) (inputs attributes : Nat)
    (plans : List Unit) (out : OutSecs) (rows : Rows) : Option Exit := do
  -- bb393 → bb396
  guard (!site.scripted)
  -- bb396 → bb397
  guard (!site.relocatable)
  -- bb397 → bb399
  guard (!site.lld)
  let (hosted, out) ← setAside out
  -- bb407 → bb409
  guard (!site.sealSet)
  -- bb410 → bb411
  let count ← Properties.merge machines inputs site.donors site.stack site.cet
  -- bb411 → bb412
  let arm := false
  -- bb412 → bb413
  guard (attributes == 0)
  -- bb447 → bb538
  let attrs := false
  -- bb548 → bb549
  guard (count == 0)
  let pads := false
  -- bb550 → bb553
  guard (count == 0)
  -- bb553 → bb563
  let prop := false
  -- bb566 → bb567
  guard (site.orphan == 0)
  -- bb579 → bb580
  let (frame, out, rows) ← sframe out rows
  -- bb584 → bb590
  if site.buildId then return .buildId out rows
  -- bb590 → bb591
  let bid := false
  -- bb591 → bb592
  guard (!site.package)
  -- bb593 → bb594
  let pkg := false
  -- bb601 → bb602
  guard (!site.memtagMode)
  -- bb603 → bb604
  let tag := false
  -- bb604 → bb605
  let metadata : Metadata := ⟨bid, pkg, tag, prop, attrs, arm, frame.isSome, pads⟩
  -- bb606 → bb607
  let out ← mark plans out
  return .marked out rows hosted metadata
-- End normal MIR

end DriverPcMetadata
