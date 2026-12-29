import DriverPairCopies

/-! Concrete controls at the serial job boundary. Keep all other jobs
fixed while changing either the provider address or one caller byte. -/
namespace LinkReference.Equivalence.DriverPairCopies.Controls
open DriverImageEdges LinkRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def atTarget (dst : Nat) : DriverImageEdges.Placement :=
  ⟨{},0,0x401000,dst,⟨1,64,0x401000,10,10⟩,⟨1,74,0x402000,2,2⟩⟩

private def sites : DriverImageSections.Sites Nat :=
  ⟨0,2,1,3,0x401000,0x401008,0x402000,0x402001⟩

private def batch (code : ByteArray) : Dispatch Nat where
  start j := if j = 0 then 64 else 71+j
  out
    | 0 => code
    | 1 => ⟨#[195]⟩
    | 2 => ⟨#[5]⟩
    | _ => ⟨#[6]⟩
  checked := [0,1,2,3]
  issued := [3,1,0,2]
  plan := ⟨#[],⟨#[],[],64,0⟩,fun _ _ => .inputs,75,75⟩

private def good : ByteArray := ⟨#[72,141,5,1,0,0,0,195]⟩

theorem live : Slices (batch good) (atTarget 0x401008) sites :=
  ⟨by decide +kernel,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

private def inputs : Content :=
  ⟨(batch good).issued.flatMap (batch good).payload,[]⟩

/-- A permuted queue with the four complete emits. This test concerns
the accumulator and ownership only, before parsing an ELF image. -/
theorem dispatched : Serial (batch good) 75 inputs [] [] where
  size_eq := rfl
  pairs := by decide +kernel
  perm := by decide +kernel
  acc := rfl
  facts := by
    have range : ∀ z ∈ inputs.inputs, 64 ≤ z.1 ∧ z.1 < 75 := by decide +kernel
    constructor
    · exact ⟨by decide +kernel,(fun _ _ m => by cases m),by decide +kernel⟩
    · intro g
      cases g with
      | inputs => exact fun z m => (range z m).2
      | _ => intro z m; cases m
    · exact DriverWriters.preserves_of_mem fun z m => .inr (range z m)
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
    all_goals intro z m; cases m

theorem moved : ¬ Slices (batch good) (atTarget 0x401009) sites := by
  intro bad
  have eq := congrArg (fun b : ByteArray => b.data[3]?) bad.code
  exact absurd (show (some 1 : Option UInt8) = some 2 from eq) (by decide)

theorem highByte :
    ¬ Slices (batch ⟨#[72,141,5,1,0,0,128,195]⟩) (atTarget 0x401008) sites := by
  intro bad
  have eq := congrArg (fun b : ByteArray => b.data[6]?) bad.code
  exact absurd (show (some 128 : Option UInt8) = some 0 from eq) (by decide)

theorem lostReturn :
    DriverPatchRead.signed ⟨#[72,141,5,1,0,0,0,0]⟩ 3 = 1 ∧
    ¬ Slices (batch ⟨#[72,141,5,1,0,0,0,0]⟩) (atTarget 0x401008) sites := by
  refine ⟨by decide +kernel,fun bad => ?_⟩
  have eq := congrArg (fun b : ByteArray => b.data[7]?) bad.code
  exact absurd (show (some 0 : Option UInt8) = some 195 from eq) (by decide)

theorem backward :
    caller 0x401008 0x401000 = ⟨#[72,141,5,241,255,255,255,195]⟩ ∧
    DriverPatchRead.signed (write (zeros 12)
      (DriverWriters.emit 2 (caller 0x401008 0x401000).data.toList)) 5 = -15 :=
  ⟨by kernel_rfl,by decide +kernel⟩

#print axioms live
#print axioms dispatched
#print axioms moved
#print axioms highByte
#print axioms lostReturn
#print axioms backward
end LinkReference.Equivalence.DriverPairCopies.Controls
