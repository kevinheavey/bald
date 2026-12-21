import RelrFileHistory

/-! The language front ends can produce hundreds of relocations in
one code contribution. Replay fixed-width writes into an array once
instead of searching the write queue and input list for every byte. -/
namespace LinkReference.Dynamic
open Relr.Store Relr.FileHistory

def patched (xs : List Nat) (ws : List Write) :=
  read (queue (fun i => xs.getD i 0) ws) 0 xs.length

def patchedArray (xs : List Nat) (ws : List Write) :=
  let buf := xs.toArray
  if ∀ w ∈ ws, stop w ≤ buf.size then
    read (asFile (materialize buf ws)) 0 buf.size
  else patched xs ws

/-- The slow path preserves the semantics of out-of-bounds writes.
No separation assumption is needed, including for overlapping fields. -/
@[csimp] theorem patched_eq : patched = patchedArray := by
  funext xs ws
  dsimp only [patchedArray]
  split
  · next fit =>
    rw [materialize_exact _ _ fit,List.size_toArray]
    have same : asFile xs.toArray = (fun i => xs.getD i 0) := by
      funext i
      simp [asFile,List.getD]
    rw [same]
    rfl
  · rfl

end LinkReference.Dynamic
