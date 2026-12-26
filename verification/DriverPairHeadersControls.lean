import DriverPairHeadersCore
import DriverStaticProtectionTests

/-! Change p_flags of a nonempty load. Each image must still open,
keep its GNU_STACK and pass the page and alignment checks. -/
namespace LinkReference.Equivalence.DriverPairHeaders.Controls
open SystemLink.Meaning DriverStaticProtection.Tests

private def inspect (flags : Nat) : Option (Bool × Bool × Bool × Bool) := do
  let b := (image 0x6474e551 6 8).set! 68 (UInt8.ofNat flags)
  let c := sample (← (File.open b places.startup).toOption)
  return (DriverProtectPair.wx c.view.access,c.headers,c.stepped,c.pages)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem readableCode : inspect 5 = some (true,true,true,true) := by decide +kernel

theorem executeOnly : inspect 1 = some (true,false,true,true) := by decide +kernel

theorem writableCode : inspect 7 = some (false,false,true,true) := by decide +kernel

end LinkReference.Equivalence.DriverPairHeaders.Controls
