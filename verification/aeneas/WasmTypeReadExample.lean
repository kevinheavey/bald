import WasmTypeRead
import RunForward

/-! A type section with two types, of which the second refers to the first. Bald accepts it and holds these types. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_types RunForward WasmTypeRead
open WasmTypeGroups (Good func)
namespace WasmTypeReadExample

/-- `(func (param i32))` and `(func (param (ref null 0)))`. -/
def section_ : Slice Std.U8 := .from [2#u8,0x60#u8,1#u8,0x7f#u8,0#u8,0x60#u8,1#u8,0x63#u8,0#u8,0#u8] (by simp; scalar_tac)
def none_ : types.InputTypes := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩
def held : _root_.Array WasmLink.FuncType := #[⟨[.i32],[]⟩,⟨[.ref true 0],[]⟩]

theorem read : WasmLink.Tables.funcType.vec.get (LinkBytes.bytes section_.val) 0 = .ok (held,10) := by
  rw [section_,Slice.from_val]; decide +kernel

/-! The packed form of `(ref null 0)` is 32867. Of the last two pairs, each overflow mode needs one. -/
theorem joined {h h'} : num .U32 99 h ||| num .U32 32768 h' = num .U32 32867 (by decide) :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (show (99#32 ||| 32768#32 : BitVec 32) = 32867#32 from by decide)
theorem packed {h} : (num .U32 64 h <<< 9#i32 : Result Std.U32) = ok (num .U32 32768 (by decide)) := (Straight.shl _ _ (by decide)).trans rfl
theorem opened_ {h} : (num .U32 32867 h >>> 9#i32 : Result Std.U32) = ok (num .U32 64 (by decide)) :=
  (Straight.shr _ _ (by decide)).trans (congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr (show (32867#32 >>> 9 : BitVec 32) = 64#32 from by decide)))
theorem packed' {h} : Std.U32.wrapping_shl (num .U32 64 h) (IScalar.hcast .U32 9#i32) = num .U32 32768 (by decide) := (Straight.shlU32 _ _ (by decide)).trans rfl
theorem opened' {h} : Std.U32.wrapping_shr (num .U32 32867 h) (IScalar.hcast .U32 9#i32) = num .U32 64 (by decide) :=
  (Straight.shrU32 _ _ (by decide)).trans ((UScalar.eq_equiv_bv_eq _ _).mpr (show (32867#32 >>> 9 : BitVec 32) = 64#32 from by decide))

theorem accepted : ∃ t, types.InputTypes.read none_ section_ = ok (.Ok (),t) := by
  unfold types.InputTypes.read types.InputTypes.read_loop0
  forward [section_,none_,bald_wasm_binary.binary.Reader.new,bald_wasm_binary.binary.Reader.u32,types.InputTypes.read_loop0.body,joined,packed,opened_,packed',opened']

theorem backward : Backward held.toList := by
  have none_ : WasmTypeKeys.refs (WasmTypeKeys.all ⟨[.i32],[]⟩) = [] := by decide +kernel
  have one : WasmTypeKeys.refs (WasmTypeKeys.all ⟨[.ref true 0],[]⟩) = [0] := by decide +kernel
  intro i t h j mem
  match i with
  | 0 => cases h; rw [none_] at mem; cases mem
  | 1 => cases h; rw [one] at mem; rw [List.mem_singleton.mp mem]; decide
  | i+2 => cases h

/-- Type 1 takes a reference to type 0. -/
theorem second : ∃ t f, types.InputTypes.read none_ section_ = ok (.Ok (),t) ∧ types.InputTypes.function t 1#u32 = ok (.Ok f) ∧ func f = ⟨[.ref true 0],[]⟩ := by
  obtain ⟨t,run⟩ := accepted
  obtain ⟨_,run',kept⟩ := types_read none_ ⟨rfl,rfl⟩ section_ held 10 read backward
  obtain rfl := WasmRun.same (run.symm.trans run')
  obtain ⟨_,call,f,rfl,-,is⟩ := function_reads (kept rfl) 1#u32
  exact ⟨t,f,run,call,is⟩

#print axioms second
end WasmTypeReadExample
