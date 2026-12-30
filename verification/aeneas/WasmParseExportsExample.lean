import WasmParseExports
import RunForward

/-! `export_name("go")` on function 3. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_parse LinkBytes RunForward
namespace WasmParse.ExportsExample

def one : Slice Std.U8 := .from [1#u8,2#u8,103#u8,111#u8,0#u8,3#u8] (by simp; scalar_tac)
def noFrames : bald_wasm_object_sections.Frames := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

theorem one_read : WasmLink.Tables.exportEntry.vec.get (input ⟨one,0#usize⟩) 0 = .ok (#[⟨"go",.func,3⟩],6) := by
  unfold input one; rw [Slice.from_val]; decide +kernel

theorem one_accepted : ∃ v, parse.exports one noFrames = ok (.Ok v) := by
  unfold parse.exports parse.exports_loop
  forward [one,noFrames,parse.exports_loop.body,bald_wasm_binary.binary.Reader.new,bald_wasm_binary.binary.Reader.u32,bald_wasm_binary.binary.Reader.name,
    bald_wasm_binary.binary.Reader.name_ref,bald_wasm_binary.binary.Reader.blob]

theorem one_exported : ∃ v e, parse.exports one noFrames = ok (.Ok v) ∧ v.val = [e] ∧ CoreLink.named e.1 = "go" ∧ e.2.val = 3 := by
  obtain ⟨v,run⟩ := one_accepted
  obtain ⟨_,run',⟨r,-,-,v',rfl,same⟩ | ⟨e,rfl⟩⟩ := exports_read one noFrames rfl _ _ one_read
  · obtain ⟨e,l,is,rest,ev⟩ := List.forall₂_cons_right_iff.mp same
    cases rest
    exact ⟨v',e,run',ev,is.1,is.2.1⟩
  · exact absurd (WasmRun.same (run.symm.trans run')) nofun

#print axioms one_exported
end WasmParse.ExportsExample
