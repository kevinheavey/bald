import DriverBufferBorrows
import DriverFreshCapacityControls

namespace LinkReference.Equivalence.DriverProductionObserve.BufferChain.Controls
open DriverFreshCapacity

private def input : Input Unit Unit :=
  ⟨DriverFreshCapacity.Controls.live,id,fun _ => some 17,fun _ => 15⟩

private def shares : PcReturn :=
  ⟨1,12,⟨#[72,141,5,0,0,0,0,195]⟩,⟨#[1,0,0,0]⟩,⟨#[72,141,5,1,0,0,0,195]⟩,
   ⟨#[195]⟩,⟨#[5]⟩,⟨#[6]⟩⟩

private def fail : Edit Nat := fun b => (.error 42,b)
private def pass : Edit Nat := fun b => (.ok (),b)
private def sites : PrefixCalls Nat :=
  ⟨fun _ => .ok shares,0,0,fail,pass,pass,some (.error 43)⟩

-- The late worker and auxiliary errors would both be visible if enabled.
private def job := smallJob input (fun _ => sites) ()

example {T : LinkRoutes.Types} {G P R D : Type} (r : Sites T Nat G P R D Unit) :
    Borrows job ((install r input (fun _ => 44)).fresh ()) := by
  apply borrows input (fun _ => sites) r (fun _ => 44) () ⟨rfl,rfl⟩
  intro z ok x hx
  have fit := (acquired input r (fun _ => 44) () ok).2.2
  cases hx
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,?_⟩
  simp only [front,ByteArray.size_extract,Nat.min_eq_left fit]
  decide

private def bytes : ByteArray := ⟨#[9,0,0,0,0,0,0,0,0,0,8,7,0,0,4,3,2]⟩
#guard ((run job (.ok bytes)).bind Except.toOption).map ByteArray.data ==
  some #[9,72,141,5,1,0,0,0,195,195,8,7,5,6,4,3,2]

example : ¬shares.Owned (front 13 bytes) := fun h => (by decide : ¬shares.dataAt + 2 ≤
    (front 13 bytes).size) h.fits

example : ¬({shares with dataAt := 9}).Owned bytes :=
  fun h => (by decide : ¬shares.text + 9 ≤ 9) h.apart

example : ¬({shares with provider := ⟨#[1,2]⟩}).Owned bytes :=
  fun h => (by decide : ¬(⟨#[1,2]⟩ : ByteArray).size = 1) h.provider

example : ¬({shares with caller := shares.source}).Owned bytes :=
  fun h => (by decide : shares.caller.data ≠ shares.source.data)
    (congrArg ByteArray.data (Except.ok.inj (show (Except.ok shares.caller : CoreLink.Result _) =
      .ok shares.source from h.patch)))

example : copyAt (fun _ => .error (17,bytes)) ByteArray.empty = (.error 17,bytes) := rfl
example : auxiliaryAt 1 0 fail bytes = (.error 42,bytes) := rfl
example : auxiliaryAt 0 1 fail bytes = (.error 42,bytes) := rfl
example : workerAt (some 65535) sites.worker = none := rfl
example : workerAt (some 65536) sites.worker = some (.error 43) := rfl

end LinkReference.Equivalence.DriverProductionObserve.BufferChain.Controls

/-- Source drift guard for the small mapping and empty auxiliary projection.
Run from the root alongside DriverBufferChainCheck in both MIR profiles. -/
def main : IO Unit := do
  for (path,pin) in [("bald-output-prepare/src/lib.rs",5934922893172867882),
      ("bald-output-policy/src/output.rs",2325013954052531222),
      ("bald-output-synthetic/src/lib.rs",4509211464920267659)] do
    unless hash (← IO.FS.readFile ("crates/" ++ path)) == (pin : UInt64) do
      throw (IO.userError ("check buffer borrow projection against " ++ path))
  IO.println "Buffer borrow source checks passed"
