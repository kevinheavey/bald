import WasmImportNames

/-! Five globals, of which three are a loader's. -/
open Aeneas Aeneas.Std Result bald_wasm_import_names
namespace WasmPlacesCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def import_ (module : Str) (n : Std.U32) : bald_wasm_object.object.Import := ⟨module, toStr "", n⟩
def globals : alloc.vec.Vec bald_wasm_object.object.Import :=
  ⟨.from [import_ (toStr "GOT.mem") 0#u32, import_ (toStr "env") 1#u32, import_ (toStr "GOT.func") 2#u32, import_ (toStr "env") 3#u32,
    import_ (toStr "GOT.mem") 4#u32] (by simp; scalar_tac)⟩

/-- Where each went, and what is there then. -/
def reordered : Option (Option (List Nat) × List Nat) := do
  let (places, items) ← get (got_order.reorder globals ⟨.from [4#u32] (by simp; scalar_tac)⟩)
  return (places.map (·.val.map (·.val)), items.val.map (·.ty.val))

def PlaceMap := reordered
def PlaceMoved := reordered
def PlaceSeen := reordered
def PlaceRest := reordered

/-- A function behind two tags. -/
def PlaceBoth : Option (List (Nat × Nat)) := do
  let order ← get (type_import_order.merge (.from [some (5#usize,0#usize)] (by simp; scalar_tac)) (.from [some (0#usize,0#usize),some (1#usize,0#usize)] (by simp; scalar_tac)))
  return order.val.map fun p : Std.U8 × Std.U32 => (p.1.val, p.2.val)

end WasmPlacesCases
