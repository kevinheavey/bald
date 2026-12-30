import WasmSegments

/-! Three segments and how each kind of module stores them. -/
open Aeneas Aeneas.Std Result bald_wasm_segments
namespace WasmDataCases

instance types : Foreign Unit where
  type0 := Unit

instance calls : Calls Unit where
  function0 _ f := ok (.Ok (), f)
  function1 _ f := ok (.Ok (), f)
  function2 _ v _ := ok (.Ok (), v)
  function3 _ v := ok (.Ok (), v)
  function4 _ v _ := ok (.Ok 0#usize, v)
  function5 _ _ _ _ := ok ()

/-- For the lengths of the lists below. -/
macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

def shown (r : Result ((core.result.Result Unit anyhow.Error) × alloc.vec.Vec Std.U8)) : Option (Option (List Nat)) :=
  match r.match with
  | .ok (.Ok _, out) => some (some (out.val.map (·.val)))
  | .ok (.Err _, _) => some none
  | _ => none

/-- After one byte of the output: a segment at 8 and a passive one. -/
def emitted := shown (segments.emit_data (core.iter.traits.iterator.IteratorVecIntoIter (Option Std.U64 × Slice Std.U8)) ⟨fun v => ok v, fun _ v => ok v⟩
  (vec [9#u8]) (vec [(some 8#u64, slice [1#u8, 2#u8]), (none, slice [3#u8])]) false)

/-- The same with room for a third, which is not stored, between two that are. -/
def moved := shown (segments.emit_movable (core.iter.traits.iterator.IteratorVecIntoIter (Slice Std.U8)) (vec [9#u8]) 2#u32 (vec [slice [3#u8]])
  (slice [⟨"", ⟨some 1#u32, 1#u64, 2#u32, false⟩, .Borrowed (slice [1#u8, 2#u8])⟩, ⟨"", ⟨none, 3#u64, 2#u32, false⟩, .Borrowed (slice [])⟩,
    ⟨"", ⟨some 1#u32, 5#u64, 1#u32, false⟩, .Borrowed (slice [7#u8])⟩]) false 4#u32)

def DataId := emitted
def DataFlag := emitted
def MovedZero := moved
def MovedBase := moved
def MovedPlace := moved

/-- The name of the output segment, as numbers. -/
def SegmentName : Option (List Nat) := match (segments.name (toStr ".data.x") false true).match with
  | .ok label => some (label.val.map (·.val))
  | _ => none

end WasmDataCases
