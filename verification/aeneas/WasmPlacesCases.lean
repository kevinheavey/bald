import WasmImportNames

/-! Five keys of which three are distinct, and five globals of which three are a loader's. -/
open Aeneas Aeneas.Std Result bald_wasm_import_names
namespace WasmPlacesCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def bytes : core.cmp.Eq Std.U8 where partialEqInst := core.cmp.PartialEqU8
def never : core.hash.Hash Std.U8 where hash := fun _ _ _ => fail .panic
def given : core.ops.function.FnOnce Std.U8 Unit Std.U8 where call_once x _ := ok x

/-- The number of each key, and the items. -/
def interned : Option (List Nat × List Nat) := do
  let (_, items, places) ← [7#u8, 5#u8, 7#u8, 5#u8, 6#u8].foldlM (init := (([] : List (Std.U8 × Std.U32)), alloc.vec.Vec.new Std.U8, ([] : List Nat)))
    fun (ids, items, places) key => do
      let (place, ids, items) ← get (numbers.intern bytes never given ids items key key)
      return (ids, items, places ++ [place.val])
  return (places, items.val.map (·.val))

def import_ (module : Str) (n : Std.U32) : bald_wasm_object.object.Import := ⟨module, toStr "", n⟩
def globals : alloc.vec.Vec bald_wasm_object.object.Import :=
  ⟨.from [import_ (toStr "GOT.mem") 0#u32, import_ (toStr "env") 1#u32, import_ (toStr "GOT.func") 2#u32, import_ (toStr "env") 3#u32,
    import_ (toStr "GOT.mem") 4#u32] (by simp; scalar_tac)⟩

/-- Where each went, and what is there then. -/
def reordered : Option (Option (List Nat) × List Nat) := do
  let (places, items) ← get (got_order.reorder globals ⟨.from [4#u32] (by simp; scalar_tac)⟩)
  return (places.map (·.val.map (·.val)), items.val.map (·.ty.val))

def PlaceNew := interned
def PlaceKept := interned
def PlaceMap := reordered
def PlaceMoved := reordered
def PlaceSeen := reordered
def PlaceRest := reordered

end WasmPlacesCases
