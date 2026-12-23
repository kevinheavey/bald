import LinkReferenceDynamicCompareCode
import LinkReferenceFrameStream

/-! Compare loaded zR frames at the two text placements. GNU ld and Bald
can add frames for the generated x86-64 PLT. Check their extents and
CFA programs against PLT0, the cold continuations and the bound entries. -/
namespace LinkReference.Dynamic.Compare.Unwind
open Relr.Elf Relr.Dynamic LinkObjects.Unwind
open Frames (Live)
open Frames.Stream (Snapshot)

/-- The CFA is rsp+16 at entry and rsp+24 after the push at PLT0.
For a stub the expression switches from rsp+8 to rsp+16 after its
push. PC modulo 16 identifies the point of the transition. -/
def pltRulesFor (ibt : Bool) : List Nat :=
  [0,0x0e,16,0x46,0x0e,24,0x4a,0x0f,11,0x77,8,0x80,0,0x3f,0x1a,
    if ibt then 0x39 else 0x3b,0x2a,0x33,0x24,0x22]

def pltRules := pltRulesFor false

end LinkReference.Dynamic.Compare.Unwind
