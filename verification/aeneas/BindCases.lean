import Element

/-! Executable observations include the old symbol vector on late
failure, both index encodings and direct function binding. -/
open Aeneas Aeneas.Std Result element
namespace Wasm.BindCases

abbrev Key := Std.U8 × Std.U32
abbrev Snapshot := Nat × List Nat × List (Nat × Nat)

def table (k : Key) : Result (Option Std.U32) :=
  ok (if k.2.val < 2 then
    if k.1 = 0#u8 then some (if k.2 = 0#u32 then 3#u32 else 4#u32)
    else some (if k.2 = 0#u32 then 5#u32 else 6#u32)
  else none)

def status : core.result.Result Unit Str → Nat
  | .Ok _ => 0
  | .Err e =>
    if e = toStr "passive element reference has no linking symbol" then 1
    else if e = toStr "invalid element type index" then 2
    else 3

def indices : Body → List Nat
  | .Function id => [id.val]
  | .Decoded d => d.references.val.map fun r => r.index.val

def test (body : Body) : Option Snapshot :=
  let initial : Expression := ⟨body,alloc.vec.Vec.from [(0#u8,42#u32)] (by scalar_tac)⟩
  let run := Expression.bind_with (BuiltinFn Key (Option Std.U32)) initial table 2#usize
  match run.match with
  | .ok (r,after) =>
    some (status r,indices after.body,after.symbols.val.map fun k => (k.1.val,k.2.val))
  | _ => none

def pair (a b : Operand) (i j : Std.U32) :=
  test (.Decoded ⟨alloc.vec.Vec.from [1#u8,2#u8] (by scalar_tac),
    alloc.vec.Vec.from [⟨0#usize,1#usize,a,i⟩,⟨1#usize,2#usize,b,j⟩] (by scalar_tac)⟩)

def BindCode := pair .Function .Global 0#u32 1#u32
def BindHeap := pair .SignedHeapType .Global 0#u32 1#u32
def BindBound := pair .Function .TypeIndex 0#u32 2#u32
def BindBadType := BindBound
def BindRollback := BindBound
def BindLookup := BindCode
def BindMissing := pair .Function .Global 0#u32 2#u32
def BindKind := BindCode
def BindSaved := BindCode
def BindSkip := BindHeap
def BindValue := BindCode
def BindPublish := BindCode
def BindDirect := test (.Function 1#u32)
def BindSingle := BindDirect
end Wasm.BindCases
