import Overlap

/-! Threshold, last lookback byte, and both ends of an overlap. -/
open Aeneas Aeneas.Std Result overlap
namespace Wasm.FieldCases

def answer (r : Result Bool) : Option Bool :=
  match r.match with
  | .ok b => some b
  | _ => none

def probe (atByte len : Std.Usize) := answer (indexed_overlap
  (BuiltinFn Std.Usize (Option Std.Usize)) 9#usize 14#usize
  (fun x => ok (if x = atByte then some len else none)))

def MapThreshold := answer (use_index 128#usize 128#usize)
def MapDuplicates := answer (use_index 129#usize 128#usize)
def MapWindow := probe 0#usize 10#usize
def MapTouch := probe 0#usize 9#usize
def MapEnd := probe 13#usize 1#usize
def MapGap := probe 7#usize 1#usize

end Wasm.FieldCases
