import DriverScanJoinChanged
import DriverScanUsesControls
import Batteries.Tactic.OpenPrivate

/-! Feed both results of the existing two-global flag producer control
to the parsed caller. This tests the flag setter and index arithmetic
independently of constructing a full resolution walk for the example. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanJoinFlags
open DriverPositiveExample DriverReadJoin DriverScanJoinControls DriverScanJoinRun
open DriverProductionRoot.Bald (stamp)
open DriverProductionFlags DriverScanSeeds DriverScanDirect
open Scan.Static Scan.Loop
open DriverScanUses.Controls
open private files source built from DriverScanUsesControls
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def Produced (v : BaldStage.Parsed World) (info flag : Std.U8) : Prop :=
  let t := inputs v flag 6#u64
  collect (policy (files info) source t.options.publish_weak) 0 source.globals.val =
    ok t.common.global_flags.val

theorem switched (wide : System.Platform.numBits = 64) (par origin) :
    ∃ u r, parse (sampleReader par origin) "a.o" PC.first = some u ∧
    let v := stamp origin 0 u
    Measured v r ∧ Produced v 18#u8 6#u8 ∧ Produced v 26#u8 22#u8 ∧
    globalAt (context (inputs v 6#u8 6#u64)) (row r).symbol = some 1#u32 ∧
    ifuncAt (context (inputs v 6#u8 6#u64)) r = none ∧
    ifuncAt (context (inputs v 22#u8 6#u64)) r = some (.Global 1#u32) ∧
    ¬ Use (context (inputs v 22#u8 6#u64)) r := by
  obtain ⟨u,r,call,h⟩ := DriverScanJoinRun.run wide par origin
  let v := stamp origin 0 u
  exact ⟨u,r,call,h,
    built 18#u8 6#u8 (inputs v 6#u8 6#u64).options.publish_weak (.inl ⟨rfl,rfl⟩),
    built 26#u8 22#u8 (inputs v 22#u8 6#u64).options.publish_weak (.inr ⟨rfl,rfl⟩),
    DriverScanJoinChanged.change h⟩

#print axioms switched
end LinkReference.Equivalence.DriverScanJoinFlags
