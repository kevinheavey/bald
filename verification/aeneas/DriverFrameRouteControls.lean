import DriverFrameRouteWalk
import DriverPositiveExampleInput

/-! Run the joined projection on the PC32 caller. Exercise serial
omissions, a packed overwrite, a cross-file copy and invalid coordinates. -/
namespace DriverFrameRoute.Controls
open LinkReference.Equivalence.DriverPositiveExample DriverFrameChoice DriverFrameStorage

private def walk (p : Mir.Path) : Walk where
  path := p
  edges := Mir.branch p
  field := 0
  base := 4096
  count := 4
  lazyRow i := i == 3
  guards i := ⟨true,false,i == 3,false,false,none⟩
  args i := ⟨7,4,by decide,BitVec.ofNat 64 (8*i)⟩

private def caller := {PC.a0 with bytes := PC.first}

private def sample : Option Table := do
  let serial ← [3,1].foldlM (deliver (walk .serial) caller) (List.replicate 8 zero)
  let packed ← (List.range 8).foldlM (deliver (walk .packed) caller)
    (List.replicate 8 ⟨1,0⟩)
  let table ← [((1,1),Edit.fold (0,3)),((0,1),.moveOffset 55)].foldlM edit [serial,packed]
  return table

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem joined :
    sample.map (fun t => [(0,0),(0,1),(0,3),(1,0),(1,1),(1,4)].map (read t)) =
      some [some zero,some ⟨~~~4,55⟩,some ⟨2,7⟩,some zero,some ⟨2,7⟩,some ⟨~~~4,32⟩] := by
  decide +kernel

theorem rejected :
    deliver (walk .serial) caller (List.replicate 9 zero) 8 = none ∧
    deliver {walk .packed with base := 2^64-64} caller (List.replicate 8 zero) 1 = none ∧
    deliver {walk .serial with edges := ⟨0,0⟩} caller (List.replicate 8 zero) 1 = none ∧
    sample.bind (fun t => edit t ((1,1),.moveOffset (2^32))) = none := by
  decide +kernel

#print axioms joined
#print axioms rejected
end DriverFrameRoute.Controls
