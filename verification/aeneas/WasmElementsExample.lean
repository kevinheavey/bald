import WasmElements

/-! A segment with a function and with an expression that reads a global, and one with functions alone. -/
open Aeneas Aeneas.Std Result bald_wasm_const_expr LinkBytes WasmElements
open WasmLink.Tables (elementEntry functionRef functionType)
namespace WasmElementsExample

/-- Symbols 1 and 2 are number 11 and 12 in the output, and no other is known. -/
def index (i : Nat) : Option Std.U32 := if i = 1 then some 11#u32 else if i = 2 then some 12#u32 else none
def lookup : core.ops.function.FnMut Unit Std.U32 (core.result.Result Std.U32 anyhow.Error) where
  FnOnceInst := ⟨fun _ i => ok (match index i.val with | some n => .Ok n | none => .Err ())⟩
  call_mut _ i := ok (match index i.val with | some n => .Ok n | none => .Err (),())

theorem finds : Finds lookup () index := fun _ => rfl

def types : Slice Std.U32 := .from [70#u32,71#u32] (by simp; scalar_tac)

/-- `ref.func` of symbol 1, and `global.get` of symbol 2, whose operand has two bytes. -/
def function (i : Std.U32) : BoundExpression := ⟨.Function i,.new _⟩
def global : BoundExpression := ⟨.Decoded ⟨.from [35#u8,130#u8,0#u8,11#u8] (by simp; scalar_tac),.from [⟨1#usize,3#usize,.Global,2#u32⟩] (by simp; scalar_tac)⟩,.new _⟩

/-- Its type leaves out null, and that of the other segment has it. -/
def mixed : Element BoundExpression := ⟨24676#u32,.from [function 1#u32,global] (by simp; scalar_tac)⟩
def functions : Element BoundExpression := ⟨112#u32,.from [function 2#u32,function 1#u32] (by simp; scalar_tac)⟩

theorem known : ∀ m ∈ types.val, m.val < 1000000 := by simp [types]

/-- References to functions have no index that could change. -/
theorem kept : WasmLink.Tables.renameValue (WasmValues.places types) (WasmValues.value 24676#u32) = .ok functionType ∧
    WasmLink.Tables.renameValue (WasmValues.places types) (WasmValues.value 112#u32) = .ok (.ref true (-16)) := by
  rw [show WasmValues.value 24676#u32 = .ref false (-16) by decide +kernel,show WasmValues.value 112#u32 = .ref true (-16) by decide +kernel]
  simp [functionType,WasmLink.Tables.renameValue]

/-- **Both forms are written with the new numbers.** -/
theorem written : (∃ w, ElementBoundExpression.write lookup mixed (.new _) types () = ok (.Ok (),w) ∧
      bytes w.val = elementEntry.put ⟨.passive,functionType,#[functionRef 11,bytes [35#u8] ++ CoreLink.Codec.u32.put 12 ++ bytes [11#u8]]⟩) ∧
    ∃ w, ElementBoundExpression.write lookup functions (.new _) types () = ok (.Ok (),w) ∧
      bytes w.val = elementEntry.put ⟨.passive,functionType,#[functionRef 12,functionRef 11]⟩ := by
  have long : ¬Short mixed := fun h => by
    obtain ⟨i,is⟩ := h.2 global (by simp [mixed])
    cases is
  have short : Short functions := ⟨rfl,fun x m => by
    simp only [functions,alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨_,rfl⟩⟩
  constructor
  · obtain ⟨w,run,is⟩ := element_put lookup () types index finds mixed (.inr (.inr (.inr ⟨by decide,.inr (by decide)⟩))) (by simp [mixed]) known
      [functionRef 11,bytes [35#u8] ++ CoreLink.Codec.u32.put 12 ++ bytes [11#u8]] (by rfl) functionType kept.1
      (fun _ _ => ⟨bytes [35#u8] ++ CoreLink.Codec.u32.put 12 ++ bytes [11#u8],by simp,by decide +kernel⟩) (.new _) (Nat.le_trans (show _ ≤ 100 by simp only [ite_eq_right long]; decide +kernel) (by scalar_tac))
    rw [ite_eq_right long] at is
    exact ⟨w,run,is.trans ByteArray.empty_append⟩
  · obtain ⟨w,run,is⟩ := element_put lookup () types index finds functions (.inr (.inl (by decide))) (by simp [functions]) known
      [functionRef 12,functionRef 11] (by rfl) (.ref true (-16)) kept.2
      (fun _ no => absurd short no) (.new _) (Nat.le_trans (show _ ≤ 100 by simp only [ite_eq_left short]; decide +kernel) (by scalar_tac))
    rw [ite_eq_left short] at is
    exact ⟨w,run,is.trans ByteArray.empty_append⟩

#print axioms written
end WasmElementsExample
