import WasmValues

/-! A global that holds a reference to type 1 of its file, which is type 7 of the output. -/
open Aeneas Aeneas.Std Result bald_wasm_value_types
namespace WasmValuesExample

/-- A nullable reference to type 1, in a mutable global. -/
def reference : Std.U32 := 33635#u32
def map : Slice Std.U32 := .from [4#u32,7#u32] (by simp; scalar_tac)

theorem packed : WasmValues.Packed reference := .inr (.inr (.inl (by decide)))

theorem read : WasmValues.global reference = ⟨.ref true 1,true⟩ := by decide +kernel

theorem renamed : ∃ new, remap_value reference map = ok (.Ok new) ∧ WasmValues.Packed new ∧ WasmValues.global new = ⟨.ref true 7,true⟩ := by
  obtain ⟨r,run,is⟩ := WasmValues.remap_value_renames reference map packed
  cases r with
  | Ok new =>
    obtain ⟨good,same,value_⟩ := is
    refine ⟨new,run,good,?_⟩
    have moved : WasmLink.Tables.renameValue (WasmValues.places map) (WasmValues.value reference) = .ok (.ref true 7) := by rfl
    have value_ : WasmValues.value new = .ref true 7 := (Except.ok.inj (moved.symm.trans value_)).symm
    rw [read] at same
    exact congr (congrArg _ value_) same
  | Err _ =>
    obtain ⟨i,at_,far⟩ := is
    have : i = 1 := (Option.some.inj ((show WasmValues.refers reference = some 1 by decide +kernel).symm.trans at_)).symm
    subst this
    exact absurd (far 7 (by simp [WasmValues.places,map])) (by decide)

theorem written (out : LinkBytes.Buffer) : LinkBytes.Puts out (WasmLink.Tables.globalType.put (WasmValues.global reference)) (write_global out reference) :=
  WasmValues.write_global_put out reference packed

#print axioms renamed
#print axioms written
end WasmValuesExample
