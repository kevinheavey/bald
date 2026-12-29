import DriverEntryExisting

/-! Run with lean --run verification/DriverEntryExistingTests.lean /absolute/path/to/bald.
Exercise the exact bytes used by Reads. Compare whole native outputs,
including length and padding, with the same binary's fresh run. -/
open LinkReference.Equivalence DriverEntryExisting
open DriverFreshExits (argv)

#guard request (threshold - 1) == none
#guard request threshold == some ⟨(threshold,threshold),4⟩
#guard request (512 <<< 20) == some ⟨(512 <<< 20,512 <<< 20),16⟩
#guard request ((8 <<< 30) + 1) == some ⟨(8 <<< 30,8 <<< 30),16⟩

private def reuse : Effects Nat File where
  embedded := false
  sparse := false
  working := true
  reserved := false
  reservationHeld := false
  reusable := true
  opened := true
  mayOverwrite := true
  renamed := true
  created := true
  guard := fun _ => .ok ()
  stat := fun _ => .ok ()
  mapping := some

private def blocked := {reuse with guard := fun _ => .error 1}

example : setup (fun _ => blocked) (some (threshold - 1)) = .ok none := by rfl
example : setup (fun _ => blocked) (some threshold) = .error 1 := by rfl
example : start {blocked with opened := false} = .ok none := by rfl
example : start reuse = .ok (some .reused) := by rfl
example : start {reuse with renamed := false} = .ok (some .fresh) := by rfl
example : start {reuse with renamed := false, created := false} = .ok none := by rfl
example : start {reuse with stat := fun _ => .error 2} = .error 2 := by rfl
example : start {reuse with reserved := true} = .ok (some .reserved) := by rfl

example (mode : Bool) : installed mode (fun _ => blocked)
    {read := fun _ => some ⟨#[255]⟩} (.error 99) = .ok none := by
  rw [installed_eq]
  exact prior _ (old := ⟨#[255]⟩) rfl (by decide +kernel)

def main (args : List String) : IO Unit := do
  let [binary] := args | throw (IO.userError "expected path to bald")
  let bald ← IO.FS.realPath binary
  IO.FS.withTempDir fun dir => do
    let exe := dir / "ld.bfd"
    let out := dir / "out"
    let _ ← IO.Process.run {cmd := "ln", args := #["-s",bald.toString,exe.toString]}
    let link := IO.Process.output {cmd := exe.toString, args := argv.toArray, cwd := some dir}
    IO.FS.writeBinFile (dir / "b.o") LinkShared.second
    IO.FS.writeBinFile (dir / "a.o") (DriverScopeDisk.first .caller)
    let fresh ← link
    unless fresh.exitCode == 0 do throw (IO.userError fresh.stderr)
    let expected ← IO.FS.readBinFile out
    unless expected.size > 0 do throw (IO.userError "empty fresh output")
    for size in [0,1,expected.size,expected.size + 4096,threshold - 1,threshold] do
      -- Preserve the executable mode for the reuse eligibility check.
      IO.FS.writeBinFile out ⟨Array.replicate size 165⟩
      let result ← link
      unless result.exitCode == 0 do throw (IO.userError s!"old size {size}: {result.stderr}")
      unless (← IO.FS.readBinFile out) == expected do
        throw (IO.userError s!"old bytes or extent affected output at size {size}")
    for (k,why) in [(DriverUnifiedScope.InputKind.repeated,"duplicate"),(.renamed,"undefined")] do
      IO.FS.writeBinFile (dir / "a.o") (DriverScopeDisk.first k)
      IO.FS.writeBinFile out ⟨#[255]⟩
      let result ← link
      unless result.exitCode != 0 && result.stderr.toLower.contains why do
        throw (IO.userError s!"expected {why} diagnostic, got {result.stderr}")
    IO.println s!"existing-output pilot passed ({expected.size} bytes)"
