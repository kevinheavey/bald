import WasmPatchSaid
import WasmPatchExample

/-! An object that says what the file of WasmLinkSmall.lean says, with its function, its two segments and their three relocations. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_patch RunForward
open WasmLink.Plain (Says SaysSymbol Agree)
open WasmPatchCases (object symbol chunk vec slice)
namespace WasmPatchSaid.Example

private theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val l h

def first_ : bald_wasm_object.object.Chunk := { WasmPatchExample.first_ with alignment_and_flags := 2#u8 }
def file : bald_wasm_object.object.Object := { WasmPatchExample.file with
  functions := vec [0#u32]
  symbols := vec [{ symbol with kind := 0#u8, flags := 2#u32, «name» := toStr "f" }, { symbol with kind := 1#u8, flags := 2#u32, size := 8#u64, «name» := toStr "x" },
    { symbol with kind := 1#u8, index := 1#u32, flags := 2#u32, size := 3#u64, «name» := toStr ".L.str" }]
  data := vec [first_, WasmPatchExample.second_]
  data_names := vec [toStr ".data.x", toStr ".rodata.str"]
  data_strings := vec [false, true]
  data_passive := vec [false, false] }
def p : Patcher := { WasmPatchExample.p with inputs := ⟨vec [file], slice [vec [0#u32]], vec [true]⟩ }

theorem names : nameOf (toStr "f") = "f" ∧ nameOf (toStr "x") = "x" ∧ nameOf (toStr ".L.str") = ".L.str" ∧ nameOf (toStr ".data.x") = ".data.x" ∧
    nameOf (toStr ".rodata.str") = ".rodata.str" := by decide +kernel

/-- Only the list of relocations and the chunk's place in it count. -/
theorem listed : WasmPatch.fields file first_ = some [⟨5#u8, 0#usize, 1#u32, 4#i64⟩] ∧ WasmPatch.fields file WasmPatchExample.second_ = some [] ∧
    WasmPatch.fields file WasmPatchExample.function = some [⟨4#u8, 2#usize, 1#u32, 4#i64⟩, ⟨0#u8, 9#usize, 0#u32, 0#i64⟩] := WasmPatchExample.listed

theorem agree_nil {α β : Type} {R : α → β → Prop} : Agree R [] [] := ⟨rfl, fun i a b h => by cases h⟩
theorem agree_cons {α β : Type} {R : α → β → Prop} {a b l l'} (h : R a b) (t : Agree R l l') : Agree R (a::l) (b::l') := by
  refine ⟨congrArg (·+1) t.1, fun i x y hx hy => ?_⟩
  cases i with
  | zero => cases hx; cases hy; exact h
  | succ i => exact t.2 i x y hx hy

/-- A chunk whose bytes are given one by one. -/
theorem chunk_is {c : bald_wasm_object.object.Chunk} {b : ByteArray} {rs : List WasmPatch.Reloc} {align : Nat} {fs : _root_.Array WasmLink.Fixup}
    (contents : LinkBytes.bytes c.bytes.val = b) (list : WasmPatch.fields file c = some rs) (same : rs.map fixup = fs.toList)
    (rest : (plainChunk file c).align = align ∧ (plainChunk file c).tabled = fs.any (WasmLink.Plain.tabled ·.kind) ∧ c.retain = false ∧ c.tls = false ∧ c.grouped = false ∧
      c.discarded = false) : plainChunk file c = { WasmLink.Plain.chunk b fs with align } := by
  obtain ⟨a, d, r, s, g, x⟩ := rest
  have fixups_ : (plainChunk file c).fixups = fs.toList := by rw [← same]; simp [plainChunk, recordsOf, list]
  have bytes_ : (plainChunk file c).bytes = b := contents
  have : plainChunk file c = ⟨(plainChunk file c).bytes, (plainChunk file c).fixups, (plainChunk file c).align, (plainChunk file c).tabled, c.retain, c.tls, c.grouped, c.discarded⟩ := rfl
  rw [this, bytes_, fixups_, a, d, r, s, g, x]
  rfl

theorem file_says : Says WasmLink.Small.object (said file) [] := by
  obtain ⟨f, x, str, data_, rodata⟩ := names
  obtain ⟨one, two, three⟩ := listed
  constructor
  case code =>
    show (vec [WasmPatchExample.function]).val.map (plainChunk file) = _
    rw [vec_val]
    exact congrArg (fun c => [c]) (chunk_is (align := 0) (fs := #[WasmLink.Small.pushes, WasmLink.Small.calls])
      (by rw [show WasmPatchExample.function.bytes = WasmPatchExample.body from rfl, show WasmPatchExample.body.val = _ from Slice.from_val _ _]; decide +kernel) three (by decide +kernel) (by decide +kernel))
  case data =>
    show (vec [first_, WasmPatchExample.second_]).val.map (plainChunk file) = _
    rw [vec_val]
    have a := chunk_is (align := 2) (b := WasmLink.Small.variable_) (fs := #[WasmLink.Small.points])
      (by rw [show first_.bytes = WasmPatchExample.variable_ from rfl, show WasmPatchExample.variable_.val = _ from Slice.from_val _ _]; decide +kernel) one (by decide +kernel) (by decide +kernel)
    have b := chunk_is (align := 0) (b := WasmLink.Small.string) (fs := #[])
      (by rw [show WasmPatchExample.second_.bytes = WasmPatchExample.string from rfl, show WasmPatchExample.string.val = _ from Slice.from_val _ _]; decide +kernel) two (by decide +kernel) (by decide +kernel)
    exact congrArg₂ (fun x y => [x, y]) a b
  case symbols =>
    refine ⟨_, [], (List.append_nil _).symm, ?_, .inl rfl⟩
    simp only [said, file, vec_val, List.map_cons, List.map_nil]
    refine agree_cons ?_ (agree_cons ?_ (agree_cons ?_ agree_nil)) <;> constructor <;> simp [plainSymbol, kindOf, f, x, str] <;> decide
  case ordered => exact ⟨rfl, .nil⟩
  case comdats => exact agree_nil
  case exports => rfl
  case exported => intro e m; exact absurd (Array.mem_toList_iff.mpr m) (List.not_mem_nil)
  case names => simp only [said, file, vec_val, List.map_cons, List.map_nil, data_, rodata]; rfl
  all_goals simp [said, file, WasmPatchExample.file, vec_val]
  all_goals rfl

/-- **What the patcher needs of the object.** -/
theorem files : WasmPatch.Files p id WasmLink.Small.link := by
  refine files_said fun f x h => ?_
  match f with
  | 0 =>
    cases h
    refine ⟨WasmLink.Small.formed, file, [], ?_, file_says.unmarked, fun c m => ?_⟩
    · rw [show p.inputs.objects.val = [file] from Slice.from_val _ _]; rfl
    · rw [show file.code.val = [WasmPatchExample.function] from Slice.from_val _ _, show file.data.val = [first_, WasmPatchExample.second_] from Slice.from_val _ _] at m
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      obtain ⟨one, two, three⟩ := listed
      rcases m with rfl | rfl | rfl
      · rw [three]; rfl
      · rw [one]; rfl
      · rw [two]; rfl
  | f+1 => cases h

#print axioms files
end WasmPatchSaid.Example
