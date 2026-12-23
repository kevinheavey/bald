import WasmConstExpr

/-! One observation per kind of item, and one per form of segment. -/
open Aeneas Aeneas.Std Result bald_wasm_const_expr
namespace WasmElementCases

/-- The output index of symbol `i` is `i + 10`. -/
def next : core.ops.function.FnMut Unit Std.U32 (core.result.Result Std.U32 anyhow.Error) where
  FnOnceInst := ⟨fun _ i => do
    let n ← i + 10#u32
    ok (.Ok n)⟩
  call_mut _ i := do
    let n ← i + 10#u32
    ok (.Ok n,())

def written {T : Type} (r : Result (T × alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match r.match with
  | .ok (_,out) => some (out.val.map (·.val))
  | _ => none

def types : Slice Std.U32 := (Array.make 2#usize [70#u32,71#u32]).to_slice

def function (i : Std.U32) : BoundExpression := ⟨.Function i,.new _⟩

/-- `1, operand, 11` with one byte before the operand's place and two in it. -/
def decoded (kind : Operand) : BoundExpression :=
  ⟨.Decoded ⟨.from [1#u8,9#u8,9#u8,11#u8] (by scalar_tac),.from [⟨1#usize,3#usize,kind,1#u32⟩] (by scalar_tac)⟩,.new _⟩

def item (e : BoundExpression) := written (do
  let (r,out,_) ← BoundExpression.write next e (.new _) types ()
  ok (r,out))

def segment (ty : Std.U32) (e : BoundExpression) :=
  written (ElementBoundExpression.write next ⟨ty,.from [e] (by scalar_tac)⟩ (.new _) types ())

def ItemFunction := item (function 1#u32)
def ItemSymbol := item (decoded .Global)
def ItemType := item (decoded .TypeIndex)
def ItemHeap := item (decoded .SignedHeapType)
def SegmentShort := segment 112#u32 (function 1#u32)
def SegmentLong := segment 112#u32 (decoded .Function)
def SegmentTyped := segment 33379#u32 (decoded .Function)

end WasmElementCases
