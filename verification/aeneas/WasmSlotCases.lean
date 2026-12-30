import WasmValues

/-! Functions that are close together, functions that are far apart, three items of two objects, and five keys of
which three are distinct. -/
open Aeneas Aeneas.Std Result bald_wasm_values
namespace WasmSlotCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

/-- The entry of each function, and of one that has none. -/
def slots (functions : Slice Std.U64) : Option (List (Option Nat)) := do
  let t ← get (values.TableIndices.new functions 5#u64)
  (functions.val ++ [6#u64]).mapM fun f => do return (← get (values.TableIndices.get t f)).map (·.val)

def dense := slots (.from [9#u64, 7#u64, 8#u64] (by simp; scalar_tac))
def sparse := slots (.from [9#u64, 1000#u64, 8#u64] (by simp; scalar_tac))

/-- One function comes twice. -/
def entries : Option (List Nat) := do
  let e ← [9#u64, 7#u64, 9#u64].foldlM (init := (⟨alloc.vec.Vec.new Std.U64, ([] : List Std.U64)⟩ : numbers.Entries)) fun e f => get (numbers.Entries.add e f)
  return e.functions.val.map (·.val)
def EntryTwice := entries

/-- What three symbols of two objects have, once the second has the largest number and the third has 5. -/
def symbols : Option (List (Option Nat)) := do
  let empty := core.num.U64.MAX
  let v ← [((0#usize, 1#usize), empty), ((1#usize, 0#usize), 5#u64)].foldlM (init := (⟨[[empty, empty], [empty]], none⟩ : values.SymbolValues)) fun v (k, x) =>
    (get (values.SymbolValues.insert v k x)).map Prod.snd
  [(0#usize, 0#usize), (0#usize, 1#usize), (1#usize, 0#usize)].mapM fun k => (get (values.SymbolValues.get v k)).map (·.map (·.val))
def MarkSet := symbols
def MarkRead := symbols

def lengths : alloc.vec.Vec Std.Usize := ⟨.from [3#usize, 2#usize] (by simp; scalar_tac)⟩
def items : alloc.vec.Vec (Std.Usize × Std.Usize) := ⟨.from [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 1#usize)] (by simp; scalar_tac)⟩

def numbered : Option (List (Option Nat)) := do
  let t ← get (values.IndexedValuesU32.numbered (core.iter.traits.collect.IntoIteratorVec Std.Usize)
    (core.iter.traits.collect.IntoIteratorVec (Std.Usize × Std.Usize)) lengths items 4#u32)
  [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (1#usize, 0#usize), (1#usize, 1#usize)].mapM fun k => do
    return (← get (values.IndexedValues.get t k)).map (·.val)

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

def told : core.ops.function.FnOnce (Option (Std.U8 × Str × Option Std.U64)) Unit (Option (Std.U8 × Str × Option Std.U64)) where call_once x _ := ok x

/-- Two globals come from a loader. Then one symbol has one of those, two are the same missing thing, and two are defined. -/
def addresses : Option (List Nat × Nat) := do
  let supplied : alloc.collections.btree.map.BTreeMap (Std.Usize × Std.Usize) Std.U32 alloc.alloc.Global :=
    ⟨[((0#usize, 1#usize), 0#u32), ((1#usize, 1#usize), 1#u32)], true⟩
  let gone := some (1#u8, toStr "x", none)
  let adds := [((1#usize, 1#usize), none), ((1#usize, 0#usize), gone), ((0#usize, 0#usize), none), ((2#usize, 0#usize), gone), ((2#usize, 5#usize), none)]
  let g ← get (numbers.AddressGlobals.new supplied 7#u32)
  let g ← adds.foldlM (init := g) fun g (r, missing) => get (numbers.AddressGlobals.add told g r missing)
  let (of_, own) ← get (numbers.AddressGlobals.finish g)
  return (of_.entries.map (·.2.val), own.val.length)
def AddressFirst := addresses
def AddressPlace := addresses

def PlaceNew := interned
def PlaceKept := interned
def SlotDense := dense
def SlotSparse := sparse
def SlotFirst := numbered
def SlotNext := numbered

end WasmSlotCases
