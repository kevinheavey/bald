import Std

/-! Observable fields and primitive effects for the MIR slice. Lists retain
Rust vector order. Kinds are parametric so equality preserves every kind.
No assumption about the text, number or choice of places printed is needed. -/
namespace DriverDrainExtract

structure ResolveError (Kind : Type) where
  message : String
  kind : Kind

structure ShardOut (Kind : Type) where
  errors : List (ResolveError Kind)

structure ResolveMid (Kind : Type) where
  shard_out : List (ShardOut Kind)
  errors : List (ResolveError Kind)

variable {K : Type}

/-- Arbitrary suffix per position (empty for an untouched message).
The first argument is the limit passed to add_places. -/
abbrev Suffix := Nat → Nat → Nat → String

def appendPlaces (text : Suffix) (limit : Nat) (rows : List (ShardOut K)) :=
  rows.mapIdx fun i row =>
    ShardOut.mk (row.errors.mapIdx fun j e => { e with message := e.message ++ text limit i j })

/-- Project iter_mut().flat_map(mem::take).collect() onto the borrowed
rows and the owned collection before sorting. Vec::default is empty. -/
def collectTaken (rows : List (ShardOut K)) :=
  (rows.map fun _ => ShardOut.mk (Kind := K) [], rows.flatMap ShardOut.errors)

end DriverDrainExtract
