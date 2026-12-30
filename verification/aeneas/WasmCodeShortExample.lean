import WasmCodeShort
import WasmCodeExample

/-! The program of WasmLinkSmall.lean with `--compress-relocations`: `emit` gets the short body of its function. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code RunForward
namespace WasmCodeShortExample
open WasmBody WasmCodeExample
open WasmLink.Small (link tight image)

abbrev brief : List Std.U8 := [0#u8, 65#u8, 132#u8, 8#u8, 26#u8, 16#u8, 0#u8, 11#u8]
def input : Input := { WasmCodeExample.input with compressed := true, compressed_bodies := slice [vec brief] }

abbrev contents_ : List Std.U8 := [2#u8, 8#u8] ++ brief ++ [2#u8, 0#u8, 11#u8]

theorem emitted : emit .alone input (vec []) (vec []) = ok (.Ok (), vec (10#u8 :: 13#u8 :: contents_), vec contents_) := by
  set_option maxRecDepth 100000 in
  forward [input, WasmCodeExample.input, table, vec, slice, List.resize]

theorem bodies_ : input.compressed_bodies.val = [vec brief] := Slice.from_val _ _
theorem functions_ : input.functions.val = [(0#usize, 0#usize)] := Slice.from_val _ _
theorem brief_ : (vec brief).val = brief := Slice.from_val _ _

/-- **Stage `Code` holds.** -/
theorem shortened : WasmLink.Meaning.Code link image tight := by
  have section_ := emit_finished rfl (by
    rw [bodies_, show input.code_tail.val = [2#u8, 0#u8, 11#u8] from Slice.from_val _ _, show input.code_prefix.val = [] from Slice.from_val _ _,
      show input.code_middle.val = [] from Slice.from_val _ _, show (vec ([] : List Std.U8)).val = [] from Slice.from_val _ _]
    simp only [most, List.map_cons, brief_]
    decide) emitted
  rw [ite_eq_right (by decide)] at section_
  obtain ⟨c, fin, -⟩ := section_
  have whole : c = LinkBytes.bytes contents_ := by
    rw [fin.2, bodies_, show input.code_tail.val = [2#u8, 0#u8, 11#u8] from Slice.from_val _ _, show input.code_prefix.val = [] from Slice.from_val _ _,
      show input.code_middle.val = [] from Slice.from_val _ _]
    show CoreLink.Codec.u32.put 2 ++ _ ++ text [(vec brief).val] ++ _ ++ text [] ++ _ = _
    rw [brief_]
    decide +kernel
  refine finished_stage fin (first := []) (middle := []) (last := [[0#u8, 11#u8]]) ?_ (by rw [bodies_, functions_]; rfl) (object := id) ?_ ?_ ?_ ?_ ?_
  · exact ⟨congrArg LinkBytes.bytes (Slice.from_val _ _), congrArg LinkBytes.bytes (Slice.from_val _ _),
      by rw [show input.code_tail.val = [2#u8, 0#u8, 11#u8] from Slice.from_val _ _]; decide +kernel, by rw [functions_]; rfl, by decide⟩
  · intro o mem
    cases Array.mem_singleton.mp mem
    exact WasmLink.Small.formed
  · intro f i n h
    rcases WasmLink.Small.at_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, rfl⟩ <;> cases e
    refine ⟨WasmLink.Small.object, 0, rfl, by with_unfolding_all rfl, 0, (0#usize, 0#usize), by rw [functions_]; rfl, rfl, rfl, by decide +kernel⟩
  · intro f i n file h hf
    rcases WasmLink.Small.at_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, rfl⟩ <;> cases e
    cases hf
    refine ⟨by with_unfolding_all rfl, ⟨0, WasmLink.Small.body⟩, ⟨[], []⟩, by with_unfolding_all rfl, by with_unfolding_all rfl, fun h is => ?_⟩
    cases (show WasmLink.Meaning.defined? tight WasmLink.Meaning.isFunc tight.functions 0 = some ⟨0, WasmLink.Small.brief⟩ by with_unfolding_all rfl).symm.trans is
    with_unfolding_all rfl
  · intro f i n file g fixups q k t h hf hg hx key _ _ is
    obtain ⟨rfl, rfl, rfl, rfl⟩ := WasmLink.Small.function_cases hf hg
    cases (show WasmLink.Meaning.defined? WasmLink.Small.object.module WasmLink.Meaning.isFunc WasmLink.Small.object.code 0 =
      some #[WasmLink.Small.pushes, WasmLink.Small.calls] by with_unfolding_all rfl).symm.trans hx
    rw [bodies_] at is
    obtain rfl : q = 0 := by
      rw [functions_] at key
      match q, key with | 0, _ => rfl
    cases is
    rw [brief_, show WasmField.bytes brief = WasmLink.Small.brief.toList by decide +kernel]
    exact WasmLink.Small.brief_contents WasmPatchExample.tables
  · rw [whole, show LinkBytes.bytes contents_ = WasmLink.Tables.codeSection.put (tight.functions.map (·.body)) by decide +kernel]
    exact WasmLink.Tables.codeSection.exact _ (by decide +kernel)

#print axioms shortened
end WasmCodeShortExample
