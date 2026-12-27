import DriverDriveSetupRows
import DriverDriveSitesSetup
import DriverDriveSites

/-! Partial execution certificates for the ordinary GNU call. The outer
Option rejects unsupported MIR paths. The inner Option observes the
actual optional handle (or price). Input paths here denote File variants.
Normal library semantics for slice length, iteration, Path on these ASCII
basenames, Option, Result, conversions and drops. -/
namespace LinkReference.Equivalence.DriverDriveSetup
open Aeneas.Control Data
open Control_bald_output_policy Control_bald_elf_memory Control_DriveSetup
open Control_bald_args_common Control_bald_args_elf
open DriverProductionObserve (paths)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def caller : Bool :=
  DriverDriveSites.fullRows Control_bald_elf_driver.fn_full Control_bald_elf_driver.data_fn_full &&
  DriverDriveSites.startRows Control_bald_elf_driver.fn_start Control_bald_elf_driver.data_fn_start &&
  preRows Control_bald_elf_driver.fn_pre Control_bald_elf_driver.data_fn_pre &&
  DriverDriveSites.preRows Control_bald_elf_driver.fn_pre Control_bald_elf_driver.data_fn_pre

theorem callerOK : caller = true := by
  rw [caller, DriverDriveSites.fullOperands, DriverDriveSites.startOperands,
    DriverDriveSites.preOperands]
  decide +kernel

/-- Executable, ICF None (same discriminant as the promoted literal),
no incremental mode. The two-input length short-circuits deferral and
the stock helper host probe. The latter returns (0,0). -/
def immediate (n : Nat) : Bool :=
  deferRows fn_defer data_fn_defer (n < 1024) &&
  relocRows fn_reloc data_fn_reloc &&
  noIcfRows fn_noIcf data_fn_noIcf &&
  decide ((fn_noIcf[0]?.join.map (·.ops)) = some
    [.assign "_1" "bald_args_common::IcfArg::None {  }", .assign "_0" "&_1"]) &&
  eqIcfRows fn_eqIcf data_fn_eqIcf &&
  productionRows fn_production data_fn_production &&
  arenaRows fn_arena data_fn_arena (n ≥ 8192) &&
  stockRows fn_stock data_fn_stock (0 != 0)

theorem immediateOK : immediate paths.length = true := by decide +kernel

/-- Only one-letter extensions on the two ASCII basenames are needed.
The promoted one-byte string is "a" (checked against the ULLBC global).
bb19 returns the incoming u64 without opening the file. -/
def fileStep (bytes : Nat) (path : String) : Option Nat := do
  let suffix :: '.' :: stem := path.toList.reverse | none
  guard (!stem.isEmpty && !stem.contains '/')
  guard (extensionRows fn_extension data_fn_extension && extRows fn_ext data_fn_ext)
  guard (priceRows fn_price data_fn_price (suffix == 'a'))
  return bytes

theorem pairPrice : paths.foldlM fileStep 0 = some 0 := by decide +kernel

/-- bb8 produces Some(Archive), so Try continues and bb12 folds
from zero. bb1 of the narrow archive policy produces None. -/
def compactPrice (xs : List String) (gc : Bool) : Option (Option Nat) := do
  guard (routeRows fn_route data_fn_route (xs.length > 199) gc (xs.length ≤ 100))
  guard (decide ((fn_route[8]?.join.map (·.ops)) = some
    [.assign "_16" "bald_output_policy::memory::CompactPrepopulateRoute::Archive {  }",
     .assign "_0" "core::option::Option::Some { _0: move _16 }"]))
  guard (compactRows fn_compact data_fn_compact)
  let bytes ← xs.foldlM fileStep 0
  guard (archiveRows fn_archive data_fn_archive (bytes < 160 <<< 20))
  guard (decide ((fn_archive[1]?.join.map (·.ops)) = some
    [.assign "_0" "core::option::Option::None {  }"]))
  return none

theorem compactOK : compactPrice paths false = some none := by decide +kernel

def tag {α : Type} (v : Option α) : String :=
  if v.isSome then "core::option::Option::Some" else "core::option::Option::None"

/-- The endpoint policy returns None before invoking the price closure.
False bool::then skips moderate GC. In addition to the typed moves,
check the names of both constructors on the actual return path. -/
def small (p : Aeneas.Control.Program) (t : Table) (xs : List String) (gc : Bool) : Bool :=
  match compactPrice xs gc with
  | none => false
  | some compact =>
    giantRows fn_giant data_fn_giant (xs.length < 200) &&
    decide ((fn_giant[1]?.join.map (·.ops)) = some
      [.assign "_0" "core::option::Option::None {  }"]) &&
    smallRows p t (xs.length ≥ 200) (tag compact) (tag (none : Option Nat))
      (tag (if gc then some () else none)) &&
    decide ((p[185]?.join.map fun b => b.ops.take 2) = some
      [.assign "_113" "core::option::Option::None {  }",
       .assign "_0" "core::result::Result::Ok { _0: move _113 }"])

def absent : Bool :=
  enterRows fn_start data_fn_start false "core::result::Result::Err" &&
  small fn_start data_fn_start paths false &&
  inspectPreRows fn_inspectPre data_fn_inspectPre false

theorem absentOK : absent = true := by
  unfold absent small
  rw [compactOK]
  decide +kernel

/-- Existing output alternative. On x86_64 the clamped u64 fits usize.
bb23 chooses four workers and the policy returns them unchanged. -/
def scheduled (n size : Nat) (strip : Bool) : Bool :=
  let len := min size (8 <<< 30)
  let prior := priorRows fn_start data_fn_start (n ≥ 64) (n < 256)
    (size ≥ 32 <<< 20) (len < 512 <<< 20) (n ≥ 256)
  enterRows fn_start data_fn_start false "core::result::Result::Ok" &&
  (prior .panic || prior .wrap) &&
  adjustRows fn_adjust data_fn_adjust (4 > 4) &&
  scheduleRows fn_schedule data_fn_schedule false strip

theorem scheduledOK : scheduled paths.length (32 <<< 20) true = true := by decide +kernel

theorem residualOK : residualRows fn_start data_fn_start = true := by decide +kernel

#print axioms callerOK
#print axioms immediateOK
#print axioms pairPrice
#print axioms compactOK
#print axioms absentOK
#print axioms scheduledOK
#print axioms residualOK
end LinkReference.Equivalence.DriverDriveSetup
