import WasmCompress

/-! A signed number after two bytes that stay, and an object with two functions. -/
open Aeneas Aeneas.Std Result bald_wasm_compress
namespace WasmCompressCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def shortened : Option (List Nat) :=
  let body := (Array.make 8#usize [16#u8,65#u8,255#u8,255#u8,255#u8,255#u8,127#u8,11#u8]).to_slice
  let edits : List (Std.Usize × Std.Usize × compress.Encoding) := [(2#usize,7#usize,.Number (.Signed (-1)#i64))]
  (get (compress.rewrite_loop0_loop0 (alloc.vec.Vec.from edits (by simp [edits]; scalar_tac)) body
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize)).map (·.1.val.map (·.val))

/-- The field that one round finds, with the edits so far. -/
def field : Option (List (Nat × Nat)) :=
  let body := (Array.make 8#usize [16#u8,65#u8,255#u8,255#u8,255#u8,255#u8,127#u8,11#u8]).to_slice
  let relocs : Slice bald_wasm_object.object.Reloc := .from [⟨4#u8,2#usize,0#u32,0#i64⟩] (by simp; scalar_tac)
  match get (compress.rewrite_loop0.body (core.iter.traits.collect.IntoIteratorSharedVec bald_wasm_object.object.Reloc) body
    ⟨⟨relocs,0⟩,true⟩ (alloc.vec.Vec.new _)) with
  | some (.cont (_,edits)) => some (edits.val.map fun e => (e.1.val,e.2.1.val))
  | _ => none

def ShortField := field
def ShortCopy := shortened
def ShortSign := shortened

open bald_ragged_table compress.locations

/-- Neither function has a place, or the second has one. -/
def table (second : Std.U32) : Locations :=
  .Simple ⟨.from [0#usize,2#usize] (by simp; scalar_tac),⟨.from [0#u32,second] (by simp; scalar_tac)⟩⟩

def start (l : Result Locations) (i : Std.Usize) : Option (Option Nat) :=
  (get (do let l ← l; Locations.get l (0#usize,i))).map (·.map (·.start.val))

def LocationZero := start (Locations.insert (table 0#u32) (0#usize,1#usize) ⟨0#u32,.from [] (by simp)⟩) 1#usize
def LocationHole := start (Locations.insert (table 0#u32) (0#usize,1#usize) ⟨0#u32,.from [] (by simp)⟩) 0#usize
def LocationShift := start (do
  let (_,l) ← Locations.try_shift (table 5#u32) (.from [(0#usize,1#usize)] (by simp; scalar_tac)) 2#u32
  ok l) 1#usize

end WasmCompressCases
