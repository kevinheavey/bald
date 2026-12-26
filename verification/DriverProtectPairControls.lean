import DriverProtectPairCore
import DriverStaticProtectionTests

/-! Change ELF64 program header bytes, then require the reader to
succeed in every control, including the rejected permission cases. -/
namespace DriverProtectPair.Controls
open SystemLink.Meaning SystemLink.Meaning.DriverStaticProtection.Tests

private def inspect (b : ByteArray) : Option (Bool × Bool × Bool × Bool) := do
  let c := sample (← (File.open b places.startup).toOption)
  return (wx c.view.access,c.view.allows 5 0x400100 1,c.fillable,c.pages)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- A real startup word in zero-fill storage ends exactly at p_memsz. -/
theorem exactWord : inspect (image 0 6 8) = some (true,true,true,true) := by decide +kernel

theorem shortWord : inspect (image 0 6 7) = some (true,true,false,true) := by decide +kernel

theorem readOnly : inspect (image 0 4 8) = some (true,true,false,true) := by decide +kernel

/-- Only the low byte of the first p_flags changes. -/
theorem writableCode : inspect ((image 0 6 8).set! 68 7) = some (false,true,true,true) := by
  decide +kernel

theorem noExecute : inspect ((image 0 6 8).set! 68 4) = some (true,false,true,true) := by
  decide +kernel

/-- Move the zero-fill LOAD from +4096 to +4095, keeping offset and
addresses congruent and the entire eight-byte write at +4096 covered.
The code ends at +257, well before the second load starts. -/
private def earlier (flags : Nat) : ByteArray :=
  [128,136,144].foldl (fun b p => (b.set! p 255).set! (p+1) 15) (image 0 flags 9)

theorem sharedPage : inspect (earlier 6) = some (false,true,true,false) := by decide +kernel

/-- Same page collision, but neither load writes. The general page
check still fails while the permission-specific test succeeds. -/
theorem sharedReadOnly : inspect (earlier 4) = some (true,true,false,false) := by decide +kernel

/-- r_offset at file position 232 now points four bytes before the
next page. The one RW load covers both halves, including the last
byte of the second page's four-byte prefix. -/
private def crossing (size : Nat) : ByteArray :=
  ((image 0 6 size).set! 232 252).set! 233 31

theorem twoPages : inspect (crossing 4100) = some (true,true,true,true) ∧
    inspect (crossing 4099) = some (true,true,false,true) := by
  constructor <;> decide +kernel

end DriverProtectPair.Controls
