import WasmTypes

/-! One observation per function of the type table. The file has two types,
and the second refers to the first. -/
open Aeneas Aeneas.Std Result bald_wasm_types
namespace WasmTypeCases

def seen {α β : Type} (r : Result α) (f : α → Option β) : Option β :=
  match r.match with
  | .ok a => f a
  | _ => none

def good {α β : Type} (r : Result (core.result.Result α anyhow.Error)) (f : α → Option β) : Option β :=
  seen r fun
    | .Ok a => f a
    | .Err _ => none

def nats {t : UScalarTy} (v : alloc.vec.Vec (UScalar t)) : List Nat := v.val.map (·.val)

def alone (v : Std.U32) : alloc.vec.Vec bald_wasm_rec_types.SubType :=
  .from [⟨true,none,.Func ⟨(Array.make 1#usize [v]).to_slice,1#usize⟩⟩] (by scalar_tac)

/-- The first type takes an `i32`, the second a nullable reference to the first. -/
def file {β : Type} (f : types.InputTypes → Option β) : Option β :=
  good (types.Group.new 0#u32 (alone 127#u32)) fun a =>
    good (types.Group.new 1#u32 (alone 32867#u32)) fun b =>
      f ⟨.from [a,b] (by scalar_tac),.from [] (by scalar_tac),false⟩

def signature : Slice Std.U8 := (Array.make 3#usize [96#u8,0#u8,0#u8]).to_slice

def empty : types.Types := ⟨show List (alloc.vec.Vec Std.U8 × Std.U32) from [],alloc.vec.Vec.new _,0#u32⟩

/-- A signature of the linker's own, then the same file twice. -/
def merged {β : Type} (f : List Nat → List Nat → types.Types → Option β) : Option β :=
  file fun input => seen (types.Types.intern empty signature) fun (_,t) =>
    seen (types.Types.intern_input t input) fun
      | (.Ok first,t) => seen (types.Types.intern_input t input) fun
        | (.Ok second,t) => f (nats first) (nats second) t
        | _ => none
      | _ => none

def shifted : Option (List Nat) := file fun input => good (types.InputTypes.shifted_section input 3#u32) (some ∘ nats)

def TypeGroup := shifted
def TypeHeap := shifted
def TypeShift := shifted
def TypeOutline : Option (List Nat × List Nat) :=
  good (types.Group.new 1#u32 (alone 32867#u32)) fun g => some (nats g.shape,nats g.dependencies)
def TypeKey : Option (List Nat) :=
  good (types.Group.new 1#u32 (alone 32867#u32)) fun g =>
    seen (types.Group.write_key g (Array.make 1#usize [5#u32]).to_slice (alloc.vec.Vec.new _)) (some ∘ nats)
def TypeCount : Option (Nat × Nat) :=
  seen (types.Types.intern empty signature) fun (_,t) => some (t.count.val,t.values.val.length)
def TypePlaced : Option (List (List Nat)) := merged fun _ _ t => some (t.values.val.map nats)
def TypeFound : Option (List Nat × List Nat) := merged fun a b _ => some (a,b)

def TableWide : Option (List Nat) :=
  seen (table_type.TableType.write ⟨112#u32,true,1#u64,some 2#u64⟩ (alloc.vec.Vec.new _)) (some ∘ nats)

def groups : types.TypeGroups :=
  show alloc.vec.Vec (alloc.vec.Vec Std.U8) from
    .from [.from [7#u8] (by scalar_tac),.from [8#u8] (by scalar_tac),.from [9#u8] (by scalar_tac)] (by scalar_tac)

/-- The last of three types is used first. -/
def ordered {β : Type} (f : types.FlatOrder → Option β) : Option β :=
  seen (types.TypeGroups.flat_order groups) fun o => seen (types.FlatOrder.register o 2#u32) f

def OrderFree : Option Nat := seen (types.TypeGroups.flat_order groups) fun o => some o.inverse.val.length
def OrderPlace : Option (List Nat) := ordered fun o => some (nats o.inverse)
def OrderAll : Option (List Nat) := ordered fun o => seen (types.FlatOrder.complete o) fun o => some (nats o.order)
def OrderMoved : Option (List (List Nat)) :=
  ordered fun o => seen (types.FlatOrder.complete o) fun o => seen (types.TypeGroups.retain_in_order groups o) fun
    | (_,g) => some ((show alloc.vec.Vec (alloc.vec.Vec Std.U8) from g).val.map nats)

/-- A section with `(func (param i32))` and `(func (param (ref null 0)) (result i64))`. -/
def section_ : Slice Std.U8 := (Array.make 11#usize [2#u8,0x60#u8,1#u8,0x7f#u8,0#u8,0x60#u8,1#u8,0x63#u8,0#u8,1#u8,0x7e#u8]).to_slice

/-- The parameters and results of each type, by its number. -/
def read : Option (List (List Nat × List Nat)) :=
  seen (types.InputTypes.read ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ section_) fun
    | (.Ok _,t) => [0#u32,1#u32].mapM fun i => good (types.InputTypes.function t i) fun f =>
      some ((f.values.val.take f.params.val).map (·.val),(f.values.val.drop f.params.val).map (·.val))
    | _ => none

def TypeSplit := read
def TypeAlone := read
def TypeSpot := read
def TypeIndex := read
def TypeStart : Option (List Nat) :=
  seen (types.InputTypes.read ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ section_) fun (_,t) => some (t.groups.val.map (·.start.val))

end WasmTypeCases
