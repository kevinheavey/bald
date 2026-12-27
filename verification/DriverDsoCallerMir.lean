import DynRust

/-! Normal-edge programs for collect_dso_definitions. DriverDsoCallerExtract
checks each instruction, capture, successor and closure identity on the
rustc dump. The alternative library implementation starts at bb24. We stop
there, treating its body and cleanup blocks as traps. The iterator back
edge bb55 is a normal block after the cleanup blocks. -/
namespace DriverDsoCaller.Mir
open Relr.Dynamic.Rust

inductive Op where
  | skip
  | refs
  | unordered
  | invert
  | capture
  | positive
  | limit
  | probeEnv
  | policy
  | ceil
  | parRange
  | bind
  | collect
  | serial
  | consume
  | init
  | nextHit
  | tag
  | unpack
  | finish
  | copied
  | record
  | bypass
  | empty
  | visit
  | yieldHits
  | le
  | lookup
  | tagEntry
  | push
  | start
  | addOne
  | multiply
  | clamp
  | invoke
  | wrapping
  | lt
  deriving DecidableEq, Repr

def caller : Code Op :=
  [⟨.skip, .branch 6 [(0, 2)] 1⟩,
   ⟨.refs, .next 3⟩,
   ⟨.unordered, .next 4⟩,
   ⟨.invert, .next 4⟩,
   ⟨.capture, .next 5⟩,
   ⟨.positive, .branch 23 [(0, 24)] 6⟩,
   ⟨.limit, .next 7⟩,
   ⟨.probeEnv, .next 8⟩,
   ⟨.policy, .next 9⟩,
   ⟨.skip, .branch 28 [(0, 14)] 10⟩,
   ⟨.ceil, .next 11⟩,
   ⟨.parRange, .next 12⟩,
   ⟨.bind, .next 13⟩,
   ⟨.collect, .next 15⟩,
   ⟨.serial, .next 15⟩,
   ⟨.consume, .next 16⟩,
   ⟨.init, .next 17⟩,
   ⟨.nextHit, .next 18⟩,
   ⟨.tag, .branch 45 [(0, 21), (1, 20)] 19⟩,
   ⟨.skip, .trap⟩,
   ⟨.unpack, .next 22⟩,
   ⟨.finish, .next 50⟩,
   ⟨.copied, .next 23⟩,
   ⟨.record, .next 55⟩,
   ⟨.bypass, .next 25⟩] ++ List.replicate 25 ⟨.skip, .trap⟩ ++
  [⟨.skip, .done⟩, ⟨.skip, .trap⟩, ⟨.skip, .trap⟩, ⟨.skip, .trap⟩, ⟨.skip, .trap⟩, ⟨.skip, .next 17⟩, ⟨.skip, .trap⟩]

def probe : Code Op :=
  [⟨.empty, .next 1⟩,
   ⟨.visit, .next 2⟩,
   ⟨.yieldHits, .done⟩,
   ⟨.skip, .trap⟩,
   ⟨.skip, .trap⟩]

def visit : Code Op :=
  [⟨.le, .branch 4 [(0, 4)] 1⟩,
   ⟨.lookup, .next 2⟩,
   ⟨.tagEntry, .branch 8 [(1, 3), (0, 4)] 5⟩,
   ⟨.push, .next 4⟩,
   ⟨.skip, .done⟩,
   ⟨.skip, .trap⟩]

def checked : Code Op :=
  [⟨.start, .next 1⟩,
   ⟨.addOne, .next 2⟩,
   ⟨.multiply, .next 3⟩,
   ⟨.clamp, .next 4⟩,
   ⟨.invoke, .next 5⟩,
   ⟨.skip, .done⟩]

def unchecked : Code Op :=
  [⟨.wrapping, .next 1⟩,
   ⟨.invoke, .next 2⟩,
   ⟨.skip, .done⟩]

def split (checks : Bool) := if checks then checked else unchecked

end DriverDsoCaller.Mir
