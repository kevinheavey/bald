import ThunkJumps
import PeLinkShownDll
import PeLinkShownI386
import PeLinkShownArm64

/-! **Examples for the jumps through import slots**, in programs that Bald linked: of `WriteFile` on x64, and of `Sleep` on i386 and arm64. -/
open Aeneas Aeneas.Std
open PeLink.Meaning (ShownDll.file ShownDll.view ShownDll.sound ShownI386.file ShownI386.view ShownI386.sound ShownArm64.file ShownArm64.view ShownArm64.sound)
open PeLink.Meaning.Confirm (read coded moves)
namespace JumpsExample
set_option maxRecDepth 100000

theorem x64 : (read ShownDll.file ShownDll.view).through 4208 = some 8520 :=
  ThunkJumps.amd64_jumps ShownDll.sound rfl (by unfold DelayStore.Fills; rfl) (by decide)
    (coded (r := ShownDll.view.regions.toList[0]) (List.getElem_mem _) rfl (by decide) (by decide +kernel) (by decide +kernel))

theorem i386 : (read ShownI386.file ShownI386.view).through 4104 = some 8240 :=
  ThunkJumps.i386_jumps (w := 0x402030#u32) ShownI386.sound rfl (by decide) (.inr (moves (by decide +kernel)))
    (coded (r := ShownI386.view.regions.toList[0]) (List.getElem_mem _) rfl (by decide) (by decide +kernel) (by decide +kernel))

theorem arm64 : (read ShownArm64.file ShownArm64.view).through 4104 = some 8248 :=
  ThunkJumps.arm64_jumps ShownArm64.sound rfl (by decide +kernel) ⟨by unfold DelayStore.Fills; rfl,by unfold DelayStore.Fills; rfl⟩ (by decide)
    (coded (r := ShownArm64.view.regions.toList[0]) (List.getElem_mem _) rfl (by decide) (by decide +kernel) (by decide +kernel))

#print axioms x64
#print axioms i386
#print axioms arm64
end JumpsExample
