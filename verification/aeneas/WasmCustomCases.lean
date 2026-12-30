import WasmCustoms

/-! One observation for each way in which joining custom sections could go wrong. -/
open Aeneas Aeneas.Std Result bald_wasm_customs
namespace WasmCustomCases

def placed : Option (Option Nat × Nat) :=
  match (parts.place (toStr "__llvm_covfun") 9#u32 5#usize).match with
  | .ok (start, size) => some (start.map (·.val), size.val)
  | _ => none

def CustomGap : Option (Nat × Nat) :=
  match (do
    let bytes ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    parts.join ⟨toStr "notes",alloc.vec.Vec.new _,5#usize⟩ 8#u32 bytes).match with
  | .ok c => some (c.pieces.val.length, c.len.val)
  | _ => none

def items (T : Type) : core.iter.traits.iterator.Iterator (List T) T := { next := fun rest => ok (rest.head?, rest.tail) }

/-- Where five bytes of each name go. -/
def CustomPlaces : Option (Option (List Nat)) :=
  match (parts.places (items _) ([toStr "a", toStr "b", toStr "a", toStr "b"].map (·, 5#usize, none))).match with
  | .ok starts => some (starts.map fun v => v.val.map (·.val))
  | _ => none

/-- The size of each section, for parts of 1, 2, 1 and no bytes. -/
def CustomGather : Option (List Nat) :=
  match (do
    let one ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    let two ← alloc.vec.Vec.push one 2#u8
    parts.gather (items _) [(toStr "a", 0#u32, some one), (toStr "b", 0#u32, some two), (toStr "b", 2#u32, some one), (toStr "c", 0#u32, none)]).match with
  | .ok sections => some (sections.val.map (·.len.val))
  | _ => none

/-- Nothing that an example reaches uses these types. -/
instance types : Foreign Unit := ⟨fun _ => Unit, Unit, Unit, Unit, Unit, fun _ _ _ => Unit, Unit⟩
instance calls : Calls Unit := ⟨⟩

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)
def object : bald_wasm_object.object.Object := by any
def chunk : bald_wasm_object.object.Chunk := by any
def names : core.ops.function.Fn Unit Str Bool := ⟨⟨⟨fun _ _ => ok true⟩, fun _ _ => ok (true, ())⟩, fun _ _ => ok true⟩

/-- Two objects with two sections each. One section is in a group that another object has, and the second object is not in the link. -/
def listed : Option (List (Nat × Nat)) :=
  match (do
    let custom (discarded : Bool) : bald_wasm_object.object.Custom := ⟨"notes", 0#usize, { chunk with discarded }⟩
    let one ← alloc.vec.Vec.push (alloc.vec.Vec.new _) (custom true)
    let two ← alloc.vec.Vec.push one (custom false)
    let first ← alloc.vec.Vec.push (alloc.vec.Vec.new _) { object with custom := two }
    let objects ← alloc.vec.Vec.push first { object with custom := two }
    let on ← alloc.vec.Vec.push (alloc.vec.Vec.new Bool) true
    let active ← alloc.vec.Vec.push on false
    rows.rows names objects.deref active.deref ()).match with
  | .ok rows => some (rows.val.map fun r => (r.1.val, r.2.val))
  | _ => none

def CustomGone := listed
def CustomActive := listed
def CustomAlign := placed
def CustomEnd := placed

end WasmCustomCases
