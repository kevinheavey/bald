import RunForward
import WasmLinkSmall
import WasmPatchCases
import WasmPatchContents

/-! What the patcher writes for the program of WasmLinkSmall.lean. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_patch RunForward
namespace WasmPatchExample
open WasmPatch
open WasmPatchCases (object symbol chunk places patcher vec slice)
open WasmLink.Small (link out image)

def body : Slice Std.U8 := slice [0#u8, 65#u8, 128#u8, 128#u8, 128#u8, 128#u8, 0#u8, 26#u8, 16#u8, 128#u8, 128#u8, 128#u8, 128#u8, 0#u8, 11#u8]
def variable_ : Slice Std.U8 := slice [0#u8, 0#u8, 0#u8, 0#u8, 42#u8, 0#u8, 0#u8, 0#u8]
def string : Slice Std.U8 := slice [104#u8, 105#u8, 0#u8]

def relocs := vec [(⟨4#u8, 2#usize, 1#u32, 4#i64⟩ : Reloc), ⟨0#u8, 9#usize, 0#u32, 0#i64⟩, ⟨5#u8, 0#usize, 1#u32, 4#i64⟩]
def function : bald_wasm_object.object.Chunk := { chunk with bytes := body, relocs := ⟨0#usize, 2#usize⟩ }
def first_ : bald_wasm_object.object.Chunk := { chunk with bytes := variable_, relocs := ⟨2#usize, 3#usize⟩ }
def second_ : bald_wasm_object.object.Chunk := { chunk with bytes := string, relocs := ⟨3#usize, 3#usize⟩ }
def symbols := vec [{ symbol with kind := 0#u8, flags := 2#u32 }, { symbol with kind := 1#u8, flags := 2#u32 },
  { symbol with kind := 1#u8, index := 1#u32, flags := 2#u32 }]
def file : bald_wasm_object.object.Object := { object with
  symbols, relocations := .Wide relocs, code := vec [function], data := vec [first_, second_] }

def p : Patcher := { patcher with
  inputs := ⟨vec [file], slice [vec [0#u32]], vec [true]⟩
  values := ⟨WasmPatchCases.row [0#u64, 1024#u64, 1032#u64] 3#usize, none⟩
  address_limit := 4294967295#u64
  got := ⟨[], true⟩
  dynamic_got := ⟨[], true⟩
  call_imports := []
  signature_stub_ids := []
  table_ids := .Sparse []
  data_addrs := WasmPatchCases.row [some 1024#u64, some 1032#u64] 2#usize
  resolution_cache := .Narrow (WasmPatchCases.row [core.num.U64.MAX, core.num.U64.MAX, core.num.U64.MAX] 3#usize) }

theorem resolves : Patcher.resolve p (0#usize, 0#usize) = ok (0#usize, 0#usize) := by
  set_option maxRecDepth 100000 in
  forward [p, WasmPatchCases.row, vec, slice, U64.Insts.Bald_wasm_valuesValuesResolutionValue.EMPTY]
theorem resolves' : Patcher.resolve p (0#usize, 1#usize) = ok (0#usize, 1#usize) := by
  set_option maxRecDepth 100000 in
  forward [p, WasmPatchCases.row, vec, slice, U64.Insts.Bald_wasm_valuesValuesResolutionValue.EMPTY]

theorem pic : bald_wasm_options.Options.pic p.opts = ok false := by
  forward [p, patcher, Discriminant.read_discriminant, bald_wasm_output_kind.OutputKind.read_discriminant, bald_wasm_output_kind.Threading.read_discriminant]
theorem shared : bald_wasm_options.Options.shared_memory p.opts = ok false := by
  forward [p, patcher, Discriminant.read_discriminant, bald_wasm_output_kind.OutputKind.read_discriminant, bald_wasm_output_kind.Threading.read_discriminant]
theorem number_0 : bald_wasm_values.values.SymbolValues.get p.values (0#usize, 0#usize) = ok (some 0#u64) := by
  forward [p, WasmPatchCases.row, vec, slice]
theorem number_1 : bald_wasm_values.values.SymbolValues.get p.values (0#usize, 1#usize) = ok (some 1024#u64) := by
  forward [p, WasmPatchCases.row, vec, slice]
theorem call_ : Patcher.function_value p (0#usize, 0#usize) = ok (some 0#u64) := by
  forward [p, WasmPatchCases.row, vec, slice]
theorem inside : global p.dynamic_got (0#usize, 0#usize) = ok none ∧ global p.dynamic_got (0#usize, 1#usize) = ok none := by
  constructor <;> forward [p, patcher, global]
theorem places_ (i : Std.Usize) (x : Std.U64) (h : i = 0#usize ∧ x = 1024#u64 ∨ i = 1#usize ∧ x = 1032#u64) : (do
    let s' ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index p.data_addrs 0#usize
    let x ← Slice.index_usize s' i
    ok x) = ok (some x) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> forward [p, WasmPatchCases.row, vec, slice]

theorem word_ {h} : (core.num.U32.to_le_bytes (num .U32 1028 h)).val = [4#u8, 4#u8, 0#u8, 0#u8] := by decide +kernel +revert

/-- The variable, with the address of its second word in the first one. -/
theorem data_run : Patcher.patch_data p 0#usize 0#usize places ⟨.new _⟩ =
    ok (.Ok ⟨slice [4#u8, 4#u8, 0#u8, 0#u8, 42#u8, 0#u8, 0#u8, 0#u8]⟩, ⟨.new _⟩) := by
  set_option maxRecDepth 100000 in
  forward [p, WasmPatchCases.row, vec, slice, U64.Insts.Bald_wasm_valuesValuesResolutionValue.EMPTY, file, first_, relocs, variable_, symbols, patcher,
    Discriminant.read_discriminant, bald_wasm_output_kind.OutputKind.read_discriminant, bald_wasm_output_kind.Threading.read_discriminant, symbol, object, chunk, word_]

theorem fifteen {h} : (slice (.replicate 15 0#u8) h).val.length = 15 := (congrArg List.length (Slice.from_val _ _)).trans rfl

/-- The function, with its address and its number. -/
theorem code_run {s : Slice Std.U8} (room : s.val.length = 15) : PatchSource.write ⟨p, 0#usize, function⟩ places s =
    ok (.Ok (), slice [0#u8, 65#u8, 132#u8, 136#u8, 128#u8, 128#u8, 0#u8, 26#u8, 16#u8, 128#u8, 128#u8, 128#u8, 128#u8, 0#u8, 11#u8]) := by
  set_option maxRecDepth 100000 in
  forward [room, p, WasmPatchCases.row, vec, slice, U64.Insts.Bald_wasm_valuesValuesResolutionValue.EMPTY, file, function, first_, variable_, relocs, body, symbols, patcher,
    Discriminant.read_discriminant, bald_wasm_output_kind.OutputKind.read_discriminant, bald_wasm_output_kind.Threading.read_discriminant, symbol, object, chunk]

theorem tables : WasmLink.Small.Tables (records p id) := by
  have zero : index 0 = 0#usize := index_val 0#usize
  have one : index 1 = 1#usize := index_val 1#usize
  have key0 : key (0, 0) = (0#usize, 0#usize) := by rw [key, zero]
  have key1 : key (0, 1) = (0#usize, 1#usize) := by rw [key, zero, one]
  have small : ∀ i < 2, i = 0 ∨ i = 1 := by omega
  have found : symbol? p (0, 1) = some (file, { symbol with kind := 1#u8, flags := 2#u32 }) := by
    have objects : p.inputs.objects.val = [file] := Slice.from_val _ _
    have all : file.symbols.val = _ := Slice.from_val _ _
    show (p.inputs.objects.val[0]?).bind (fun o => (o.symbols.val[1]?).bind fun s => some (o, s)) = _
    rw [objects, show [file][0]? = some file from rfl, Option.bind_some, all]; rfl
  constructor
  case fixed => show (look (bald_wasm_options.Options.pic p.opts)).getD false = false; rw [pic]; rfl
  case alone => show (look (bald_wasm_options.Options.shared_memory p.opts)).getD false = false; rw [shared]; rfl
  case noThreads => rfl
  case noTable => rfl
  case own =>
    intro i lt
    show ((look (Patcher.resolve p (key (0, i)))).map WasmPatch.row).getD (0, i) = (0, i)
    rcases small i lt with rfl | rfl
    · rw [key0, resolves]; rfl
    · rw [key1, resolves']; rfl
  case function =>
    show ((find (Patcher.function_value p (key (0, 0)))).map (·.val)).or _ = _
    rw [key0, call_]; rfl
  case variable_ =>
    show (find (bald_wasm_values.values.SymbolValues.get p.values (key (0, 1)))).map (·.val) = _
    rw [key1, number_1]; rfl
  case plain =>
    have is : (records p id).symbol ((records p id).object 0, 1) = resolved file { symbol with kind := 1#u8, flags := 2#u32 } := by
      show ((symbol? p (0, 1)).map fun x => resolved x.1 x.2).getD default = _
      rw [found]; rfl
    rw [is]
    have data : file.data.val = _ := Slice.from_val _ _
    unfold resolved
    rw [data]
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  case inside =>
    intro i lt
    show (find (global p.dynamic_got (key (0, i)))).isSome = false
    rcases small i lt with rfl | rfl
    · rw [key0, inside.1]; rfl
    · rw [key1, inside.2]; rfl
  case first =>
    show (find (do
      let s' ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index p.data_addrs (index 0)
      let x ← Slice.index_usize s' (index 0)
      ok x)).map (·.val) = _
    rw [zero, places_ 0#usize 1024#u64 (.inl ⟨rfl, rfl⟩)]; rfl
  case second =>
    show (find (do
      let s' ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index p.data_addrs (index 0)
      let x ← Slice.index_usize s' (index 1)
      ok x)).map (·.val) = _
    rw [zero, one, places_ 1#usize 1032#u64 (.inr ⟨rfl, rfl⟩)]; rfl

theorem laid : Laid p id link out image WasmLink.Small.fields where
  fits := WasmLink.Small.fits tables
  limit := ⟨false, by unfold WasmField.Limit; rfl⟩
  types := by
    intro o n t h
    have rows : p.inputs.rows.val = [vec [0#u32]] := Slice.from_val _ _
    have row0 : (vec [0#u32]).val = [0#u32] := Slice.from_val _ _
    change ((p.inputs.rows.val[o]?).bind (·.val[n]?)).map (·.val) = some t at h
    rw [rows] at h
    match o with
    | 0 =>
      rw [show [vec [0#u32]][0]? = some (vec [0#u32]) from rfl, Option.bind_some, row0] at h
      match n with
      | 0 => cases h; decide
      | _+1 => simp at h
    | _+1 => simp at h

theorem datas : file.data.val = [first_, second_] := Slice.from_val _ _
theorem file_ : p.inputs.objects.val = [file] := Slice.from_val _ _

/-- The chunks and their relocations, as the proofs want them. -/
theorem listed : fields file first_ = some [⟨5#u8, 0#usize, 1#u32, 4#i64⟩] ∧ fields file second_ = some [] ∧
    fields file function = some [⟨4#u8, 2#usize, 1#u32, 4#i64⟩, ⟨0#u8, 9#usize, 0#u32, 0#i64⟩] := by
  have one : bald_wasm_object.object.Object.relocs file first_ = ok (.Wide (slice [⟨5#u8, 0#usize, 1#u32, 4#i64⟩])) := by
    forward [file, first_, relocs, vec, slice, chunk]
  have two : bald_wasm_object.object.Object.relocs file second_ = ok (.Wide (.from [] (Nat.zero_le _))) := by
    forward [file, second_, relocs, vec, slice, chunk]
  have three : bald_wasm_object.object.Object.relocs file function = ok (.Wide (slice [⟨4#u8, 2#usize, 1#u32, 4#i64⟩, ⟨0#u8, 9#usize, 0#u32, 0#i64⟩])) := by
    forward [file, function, relocs, vec, slice, chunk]
  unfold fields
  rw [one, two, three]
  exact ⟨congrArg some (Slice.from_val _ _), congrArg some (Slice.from_val _ _), congrArg some (Slice.from_val _ _)⟩

/-- What the file reader has to say of the data segment and of the function. -/
theorem read_variable : Read p id link image WasmLink.Small.fields 0 0#usize first_ (some 1024) [WasmLink.Small.points] where
  file := rfl
  list := ⟨file, _, by rw [file_]; rfl, listed.1, rfl⟩
  whole := by rw [show first_.bytes = variable_ from rfl, show variable_.val = _ from Slice.from_val _ _]; exact ⟨_, _, _, _, rfl, rfl, by decide, by decide, rfl, trivial⟩
  plain := by intro fx mem format role known h; cases List.mem_singleton.mp mem; cases known; rcases h with h | h <;> cases h
  mine := by intro fx mem; cases List.mem_singleton.mp mem; exact ⟨rfl, by simp [WasmLink.Small.points]⟩
  claims := by
    intro fx mem
    cases List.mem_singleton.mp mem
    refine ⟨_, WasmLink.Small.claim_points, ?_⟩
    rintro t ⟨⟩
    rw [WasmLink.Small.at_]; rfl

theorem read_function : Read p id link image WasmLink.Small.fields 0 0#usize function none [WasmLink.Small.pushes, WasmLink.Small.calls] where
  file := rfl
  list := ⟨file, _, by rw [file_]; rfl, listed.2.2, rfl⟩
  whole := by
    rw [show function.bytes = body from rfl, show body.val = _ from Slice.from_val _ _]
    exact ⟨_, _, _, 0, rfl, rfl, by decide, by decide, by decide +kernel, _, _, _, 0, rfl, rfl, by decide, by decide, by decide +kernel, trivial⟩
  plain := by
    intro fx mem format role known h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (cases known; rcases h with h | h <;> cases h)
  mine := by
    intro fx mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact ⟨rfl, by rcases mem with rfl | rfl <;> simp⟩
  claims := by
    intro fx mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · refine ⟨_, WasmLink.Small.claim_pushes, ?_⟩
      rintro t ⟨⟩
      rw [WasmLink.Small.at_]; rfl
    · refine ⟨_, WasmLink.Small.claim_calls, ?_⟩
      rintro t ⟨⟩
      rw [WasmLink.Small.at_]; rfl

/-- **The data segment and the function have the contents that the claim asks for.** -/
theorem written : (∃ v offs, Patcher.patch_data p 0#usize 0#usize places ⟨.new _⟩ = ok (.Ok v, offs) ∧
      link.Contents out image false 0 1024 (WasmField.bytes variable_.val) [WasmLink.Small.points] (WasmField.bytes v.val)) ∧
    ∃ t, PatchSource.write ⟨p, 0#usize, function⟩ places (slice (.replicate 15 0#u8) (by simp; scalar_tac)) = ok (.Ok (), t) ∧
      link.Contents out image true 0 0 (WasmField.bytes body.val) [WasmLink.Small.pushes, WasmLink.Small.calls] (WasmField.bytes t.val) := by
  refine ⟨⟨_, _, data_run, ?_⟩, _, code_run fifteen, ?_⟩
  · refine (data_ok (f := 0) (n := 1024) (oi := 0#usize) (di := 0#usize) laid (by rw [file_]; rfl) (by rw [datas]; rfl) ?_ (by rw [WasmLink.Small.at_]; rfl) WasmLink.Small.segment data_run).2.1
    exact read_variable
  · refine write_ok (f := 0) laid (source := ⟨p, 0#usize, function⟩) rfl ?_ (code_run (fifteen (h := by simp; scalar_tac)))
    exact read_function

#print axioms written

end WasmPatchExample
