import WasmRoom

/-! The last byte of a padded size ends it. Small sections, before and after they get room. -/
open Aeneas Aeneas.Std Result bald_wasm_room
namespace WasmRoomCases

def RoomEnd : Option (List Nat) :=
  match (padded 5#u32).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

def written (r : Result (core.result.Result Unit bald_failure.Failure × alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match r.match with
  | .ok (.Ok (),out) => some (out.val.map (·.val))
  | _ => none

def image (parts : List Std.U8) (h : parts.length + 8 ≤ Std.Usize.max := by scalar_tac) : Slice Std.U8 :=
  .from ([0#u8,97#u8,115#u8,109#u8,1#u8,0#u8,0#u8,0#u8] ++ parts) (by simp; omega)

/-- Where the sections are: each one's id, start, contents and end. -/
def places (r : Result (Option (alloc.vec.Vec bald_wasm_room.Section))) : Option (List (Nat × Nat × Nat × Nat)) :=
  match r.match with
  | .ok (some all) => some (all.val.map fun (s : bald_wasm_room.Section) => (s.id.val,s.start.val,s.payload.val,s.end.val))
  | _ => none

def data : bald_wasm_room.Section := ⟨11#u8,8#usize,10#usize,12#usize⟩
def types : bald_wasm_room.Section := ⟨1#u8,8#usize,10#usize,12#usize⟩

/-- The first section takes two bytes for its size. -/
def RoomSections := places (sections (image ([1#u8,130#u8,1#u8] ++ List.replicate 130 7#u8 ++ [10#u8,1#u8,0#u8]) (by simp; scalar_tac)))
def RoomStart := RoomSections
def RoomZeros := written (push_room (alloc.vec.Vec.new Std.U8) 2#usize)
def RoomPlain := written (push_padded false (alloc.vec.Vec.new Std.U8) (image [1#u8,2#u8,0#u8,7#u8]) types)
def RoomCounted := written (push_padded true (alloc.vec.Vec.new Std.U8) (image [11#u8,2#u8,0#u8,7#u8]) data)
def RoomCopy := written (grow (alloc.vec.Vec.new Std.U8) (image [1#u8,2#u8,0#u8,7#u8]) types true)

/-- Whether something needs an address. -/
def told : core.ops.function.FnOnce Bool Unit Bool where call_once b _ := ok b

/-- Where data starts after an empty stack: with something to address, without, and at a base that a loader gives. -/
def starts : List (Option Nat) :=
  [(none, true), (none, false), (some 0#u64, true)].map fun (base, needs) =>
    match (data_start told base (some 0#u64) needs).match with
    | .ok n => some n.val
    | _ => none
def StartNull := starts

end WasmRoomCases
