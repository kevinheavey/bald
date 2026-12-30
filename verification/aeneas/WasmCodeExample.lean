import RunForward
import WasmPatchExample
import WasmCodePlaced

/-! The code section of the program of WasmLinkSmall.lean: its function, and an empty one of the linker's own. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code RunForward
namespace WasmCodeExample
open WasmBody
open WasmLink.Small (link out image)

abbrev filled : List Std.U8 := [0#u8, 65#u8, 132#u8, 136#u8, 128#u8, 128#u8, 0#u8, 26#u8, 16#u8, 128#u8, 128#u8, 128#u8, 128#u8, 0#u8, 11#u8]

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

/-- There is one patcher and one function that it fills in, as in WasmPatchExample.lean. -/
instance types : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit

instance calls : Calls Unit where
  function0 _ v := ok (alloc.vec.Vec.len v)
  function1 _ _ _ _ := ok ()
  function2 n := ok n
  function3 s _ := ok s
  function4 _ := ok 15#usize
  function5 _ _ s := if s.val.length = 15 then ok (.Ok (), slice filled) else fail .panic
  function6 _ oi ci := if oi = 0#usize ∧ ci = 0#usize then ok () else fail .panic
  function7 _ := ok 4#usize
  function8 _ _ s := ok (.Err (), s)
  function9 _ _ := ok false
  function10 _ := ok ⟨.new _⟩
  function11 _ _ _ _ := ok none

def table : bald_ragged_table.RaggedTable Std.U32 := ⟨slice [0#usize, 1#usize], vec [2#u32]⟩

def input : Input where
  code_offset := 17#u32
  function_count := 2#u32
  functions := slice [(0#usize, 0#usize)]
  code_offsets := .Simple table
  passive_ids := []
  element_ids := []
  pool := none
  passive_data := vec []
  patcher := ()
  code_prefix := slice []
  code_middle := slice []
  signature_prefix := 1#usize
  code_tail := slice [2#u8, 0#u8, 11#u8]
  compressed := false
  compressed_bodies := slice []
  output_data_count := 0#u32
  output_segments := slice []

/-- The number of bodies, and each with its size. -/
abbrev contents_ : List Std.U8 := [2#u8, 15#u8] ++ filled ++ [2#u8, 0#u8, 11#u8]

theorem emitted : emit .alone input (vec []) (vec []) = ok (.Ok (), vec (10#u8 :: 20#u8 :: contents_), vec contents_) := by
  set_option maxRecDepth 100000 in
  forward [input, table, vec, slice, List.resize]

theorem lengths : Lengths where
  write := by
    intro p offsets s r t run
    change (if s.val.length = 15 then ok (core.result.Result.Ok (), slice filled) else fail .panic : Result _) = _ at run
    split at run
    · next is =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [is, show (slice filled).val = filled from Slice.from_val _ _]; rfl
    · simp at run
  rewrite := by
    intro n k s r t run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (show ok (core.result.Result.Err (), s) = _ from run))
    rfl
  slot := by
    intro s n t run
    obtain rfl := Result.ok_injective (show ok s = _ from run)
    rfl

theorem source : bald_wasm_patch.Patcher.code WasmPatchExample.p 0#usize 0#usize = ok ⟨WasmPatchExample.p, 0#usize, WasmPatchExample.function⟩ := by
  forward [WasmPatchExample.p, WasmPatchExample.file, WasmPatchCases.vec, WasmPatchCases.slice]

theorem linked : Linked (fun _ => WasmPatchExample.p) (fun _ => ⟨WasmPatchExample.p, 0#usize, WasmPatchExample.function⟩) (fun _ => WasmPatchCases.places) where
  code := by
    intro q oi ci s run
    change (if oi = 0#usize ∧ ci = 0#usize then ok () else fail .panic : Result Unit) = _ at run
    split at run
    · next is => obtain ⟨rfl, rfl⟩ := is; exact source
    · simp at run
  size := by
    intro s n run
    obtain rfl := Result.ok_injective (show ok 15#usize = _ from run)
    forward [WasmPatchExample.function, WasmPatchExample.body, WasmPatchCases.slice]
  write := by
    intro s o b r t run
    change (if b.val.length = 15 then ok (core.result.Result.Ok (), slice filled) else fail .panic : Result _) = _ at run
    split at run
    · next is =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact WasmPatchExample.code_run is
    · simp at run

theorem around : Around input [] [] [[0#u8, 11#u8]] where
  before := congrArg LinkBytes.bytes (Slice.from_val _ _)
  between := congrArg LinkBytes.bytes (Slice.from_val _ _)
  after := by rw [show input.code_tail.val = [2#u8, 0#u8, 11#u8] from Slice.from_val _ _]; decide +kernel
  count := by rw [show input.functions.val = [(0#usize, 0#usize)] from Slice.from_val _ _]; rfl
  short := by decide

/-- What the earlier steps say of the function. -/
theorem known : Known WasmPatchExample.p id link out image WasmLink.Small.fields 0 0 1 [(0#usize, 0#usize)] 0 0 0 where
  file := by
    refine ⟨WasmLink.Small.object, ⟨0, WasmLink.Small.body⟩, ⟨[], []⟩, #[WasmLink.Small.pushes, WasmLink.Small.calls], rfl, by with_unfolding_all rfl,
      by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl, ?_, 0, 0#usize, 0#usize, rfl, by decide +kernel, ?_⟩
    · intro h is
      cases (show WasmLink.Meaning.defined? out WasmLink.Meaning.isFunc out.functions 0 = some ⟨0, WasmLink.Small.body'⟩ by with_unfolding_all rfl).symm.trans is
      with_unfolding_all rfl
    · intro s run
      obtain rfl := Result.ok_injective (source.symm.trans run)
      refine ⟨?_, WasmPatchExample.read_function⟩
      rw [show WasmPatchExample.function.bytes = WasmPatchExample.body from rfl, show WasmPatchExample.body.val = _ from Slice.from_val _ _]
      decide +kernel

/-- **The code section is written, and the function is placed as the claim asks.** -/
theorem placed (bits : 2^34 ≤ Std.Usize.max) : ∃ code p, emit .alone input (vec []) (vec []) = ok (.Ok (), code, p) ∧ link.Placed out image 0 (.func 0 0) := by
  refine ⟨_, _, emitted, ?_⟩
  have section_ := emit_ok lengths rfl (by
    rw [show input.code_tail.val = [2#u8, 0#u8, 11#u8] from Slice.from_val _ _, show (vec ([] : List Std.U8)).val = [] from Slice.from_val _ _]; decide) emitted
  rw [ite_eq_right (by decide)] at section_
  obtain ⟨base, c, low, contents, is⟩ := section_
  have size : c.size = 20 := by
    obtain ⟨_, _, _, _, _, size, _⟩ := contents
    rw [size, show input.code_tail.val = [2#u8, 0#u8, 11#u8] from Slice.from_val _ _]; rfl
  have bytes : c = LinkBytes.bytes contents_ := by
    rw [show (vec (10#u8 :: 20#u8 :: contents_)).val = 10#u8 :: 20#u8 :: contents_ from Slice.from_val _ _, show (vec ([] : List Std.U8)).val = [] from Slice.from_val _ _,
      show LinkBytes.bytes [] = ByteArray.empty from rfl, ByteArray.empty_append] at is
    have head : CoreLink.Codec.u32.put c.size = CoreLink.single 20 := by rw [size]; decide +kernel
    change _ = CoreLink.single 10 ++ (CoreLink.Codec.u32.put c.size ++ c) at is
    rw [head, ← ByteArray.append_assoc, show LinkBytes.bytes (10#u8 :: 20#u8 :: contents_) = (CoreLink.single 10 ++ CoreLink.single 20) ++ LinkBytes.bytes contents_ by decide +kernel] at is
    exact ((ByteArray.append_right_inj _).mp is).symm
  have files : (input.functions).val = [(0#usize, 0#usize)] := Slice.from_val _ _
  refine code_placed linked lengths contents around (table := table) rfl (fun v run => ?_) bits low (fun _ _ => rfl) WasmPatchExample.laid ?_ (by rw [files]; exact known)
  · obtain rfl := Result.ok_injective (show ok (⟨.new _⟩ : alloc.vec.Vec Bool) = _ from run)
    rfl
  · rw [bytes, show LinkBytes.bytes contents_ = WasmLink.Tables.codeSection.put (out.functions.map (·.body)) by decide +kernel]
    exact WasmLink.Tables.codeSection.exact _ (by decide +kernel)

#print axioms placed

end WasmCodeExample
