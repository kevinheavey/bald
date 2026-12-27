import DriverDriveRefusalRows
import Control_DriveRefusalText

namespace LinkReference.Equivalence.DriverDriveRefusal
open Aeneas.Control Data Control_bald_elf_driver Control_DriveRefusal

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- String globals are literal ULLBC values, unlike the promoted zero
and LARGEST whose initializers have executable bodies. -/
theorem literals : before = "undefined symbol `" ∧ assignment = "the assignment to `" ∧
    ending = "` in a script expression" := by decide +kernel

def readCode : Bool :=
  constants &&
  metadataPath data_fn_smallFile &&
  readClosure data_fn_readBytes &&
  openPath data_fn_readScript true &&
  openPath data_fn_readScript false &&
  noBytes data_fn_readScript &&
  checkZero data_fn_readScript

theorem readCode_ok : readCode = true := by decide +kernel

#print axioms readCode_ok

def quoteCode : Bool :=
  beforePath data_fn_quoted true &&
  beforePath data_fn_quoted false &&
  tickPath data_fn_quoted true &&
  tickPath data_fn_quoted false &&
  noBefore data_fn_quoted &&
  noTick data_fn_quoted &&
  gotTick data_fn_quoted &&
  suffixPath data_fn_suffix

theorem quoteCode_ok : quoteCode = true := by decide +kernel

#print axioms quoteCode_ok

def filterCode : Bool :=
  filtered data_fn_locate true &&
  filtered data_fn_locate false &&
  early data_fn_locate

theorem filterCode_ok : filterCode = true := by decide +kernel

#print axioms filterCode_ok

def setupCode : Bool :=
  collectPaths data_fn_locate &&
  filePath data_fn_inputPath

theorem setupCode_ok : setupCode = true := by decide +kernel

#print axioms setupCode_ok

def loopCode : Bool :=
  nextPath data_fn_locate true &&
  nextPath data_fn_locate false &&
  skipPath data_fn_locate false &&
  lastPath data_fn_locate false

theorem loopCode_ok : loopCode = true := by decide +kernel

#print axioms loopCode_ok

#print axioms literals
end LinkReference.Equivalence.DriverDriveRefusal
