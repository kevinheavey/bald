import WasmAsked
import WasmAskedCases

/-! The command of `WasmAskedCases` meets the hypotheses of the theorem about the names that it asks for. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_replay ParseRun WasmAskedCases WasmAskedFor
namespace WasmAskedExample

theorem named {n ids} (run : small = ok (n,ids)) : ∃ zs, List.Forall₂ (fun s z => WasmAsked.text s = ok z) ["f"] zs ∧
    Asked n (zs ++ [toStr "g",toStr "main",toStr "__wasm_call_dtors"]) (ids.val.map (·.val)) := by
  unfold small at run
  obtain ⟨⟨_,n1⟩,one,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,n2⟩,two,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,n3⟩,three,run⟩ := bind_ok.mp run
  obtain ⟨_,four,run⟩ := bind_ok.mp run
  cases same run
  have made := (WasmNamed.input_exact (WasmNamed.input_exact (WasmNamed.input_exact WasmNamed.fresh one).made two).made three).made
  simpa [slice] using WasmAsked.asked_exact made four

#guard numbers == some [1,0,2]
#print axioms named
end WasmAskedExample
