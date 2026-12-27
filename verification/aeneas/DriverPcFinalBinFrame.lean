import DriverPcFinalBinActors

/-! Scan the certified data rows of each mutable borrower. Only replay_all
reads any of these formals, by shared reborrow for linker_made. This
scan is of writes and their operands, excluding drops and switches.
As throughout, this is about
normal ULLBC, under the Rust reference and std iterator contracts. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Match a complete numbered place, including inside projections
and dereferences. In particular _16 does not count as _1. -/
private def mentions (locals : List Char) : List Char → Bool
  | [] | [_] => false
  | '_' :: x :: xs =>
    (locals.contains x && !(xs.head?.any Char.isDigit)) || mentions locals (x :: xs)
  | _ :: xs => mentions locals xs

private def places : Arg → List String
  | .move x _ | .copy x _ | .read x _ | .constant x => [x]
  | .int .. | .bool .. => []

private def values : Rhs → List String
  | .call _ args | .construct _ _ args | .array args => args.flatMap places
  | .other s => [s]
  | .use a | .not a | .cast _ a | .neg _ a => places a
  | .binary _ x y => places x ++ places y
  | .indirect c args => places c ++ args.flatMap places

private def uses (rows : Path) (locals : List Char) : List String :=
  let writes := rows.flatMap fun row => row.2.flatMap fun w => w.place :: values w.value
  writes.filter fun s => mentions locals s.toList

def frame (temp : Nat) : Bool :=
  uses applyRows "3".toList == [] &&
  uses planRows "456".toList == [] &&
  uses (replayRows temp) "234".toList == ["&(*_2) with_metadata(read _2.metadata)"] &&
  uses restoreRows "1".toList == [] &&
  uses finishRows "56".toList == []

theorem frameOK : frame 64 = true ∧ frame 63 = true := by decide +kernel

theorem mutation :
    mentions "234".toList "&mut (*_2)".toList = true ∧
    mentions "234".toList "move _24".toList = false := by decide +kernel

#print axioms frameOK
#print axioms mutation
end DriverPcFinalBin
