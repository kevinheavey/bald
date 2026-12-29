import DriverImagePagesWriter

/-! Run the two-copy header writer and reopen its result. The RX range
begins inside a page. Only its memory tail reaches the boundary. -/
namespace LinkReference.Equivalence.DriverImagePages.Controls
open SystemLink.Meaning DriverHeaderReturn DriverPositiveExample

private def input : DriverTypedHeader.Source Nat Nat Segment Unit :=
  ⟨[0,1,2],[0,1,2],(),0,[],0,0,0,4,0,false,false⟩

private def extra : Extra := ⟨0,0,0x401120,304,0,1⟩

private noncomputable def inspect (mem addr : UInt64) (flags : UInt32) :
    Option (Bool × Bool) := do
  let last : List Segment :=
    [⟨4,0,0x400000,0x400000,288,288,1⟩,
     ⟨flags,288,0x401120,0x401120,8,mem,1⟩,
     ⟨6,296,addr,addr,2,2,1⟩]
  let x := DriverTypedHeader.result input true (some 0) last
  let b ← (DriverHeaderReturn.run () extra id x (LinkRoutes.zeros 368)).toOption
  let w : SystemLink.Meaning.Places := { startup := some (0,0) }
  let f ← (File.open b w.startup).toOption
  return ((Case.mk (PC.program.grown []) w f).pages,DriverProtectPair.wx f.view.access)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem exactEnd : inspect 3808 0x402128 5 = some (true,true) := by decide +kernel

-- The bytes are disjoint but the extra zero-fill byte is on the RW page.
theorem crossed : inspect 3809 0x402128 5 = some (false,false) := by decide +kernel

theorem wrongOffset : inspect 3808 0x402129 5 = some (false,true) := by decide +kernel

theorem writableCode : inspect 3808 0x402128 7 = some (true,false) := by decide +kernel

end LinkReference.Equivalence.DriverImagePages.Controls
