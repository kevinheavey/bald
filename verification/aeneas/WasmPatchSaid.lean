import PlainObject
import WasmPatchFiles

/-! What the patcher has to know of its objects, from what the proofs about Bald's parser say of them. -/
open Aeneas Aeneas.Std Result bald_wasm_patch
open WasmLink.Plain (Says chunk_at)
open WasmLink.Meaning (Link)
namespace WasmPatchSaid
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

plain_object fun o c => (WasmPatch.fields o c).getD []

theorem fixup_same (r : bald_wasm_object.object.Reloc) : fixup r = WasmPatch.fixup r := by
  have : r.kind = 6#u8 ↔ r.kind.val = 6 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp [fixup, WasmPatch.fixup, this]

/-- A chunk that says what a part of the file says. -/
theorem has_said {o : bald_wasm_object.object.Object} {c : bald_wasm_object.object.Chunk} {body : ByteArray} {fs : List WasmLink.Fixup}
    (contents : (plainChunk o c).bytes = body) (same : (plainChunk o c).fixups = fs) (there : (WasmPatch.fields o c).isSome) : WasmPatch.Has o c body fs := by
  obtain ⟨relocs, list⟩ := Option.isSome_iff_exists.mp there
  refine ⟨?_, relocs, list, ?_⟩
  · subst contents
    have letter (b : Std.U8) : UInt8.ofNat b.val = LinkBytes.raw b := UInt8.toNat.inj (by have := b.hBounds; simp [LinkBytes.raw])
    simp [plainChunk, LinkBytes.bytes, WasmField.bytes, letter, WasmLink.Meaning.toList_data]
  · rw [← same]
    simp [plainChunk, recordsOf, list, fixup_same]

/-- **What the patcher needs of the objects.** Bald's list has the file `f` of the link at `object f`, and each chunk's relocations are in the list of its object.
Selection may have marked parts. -/
theorem files_said {p : Patcher} {l : Link} {object : Nat → Nat}
    (files : ∀ (f : Nat) file, l.files[f]? = some file → WasmLink.WellFormed file ∧ ∃ o numbers, p.inputs.objects.val[object f]? = some o ∧ Says file (said o).unmarked numbers ∧
      ∀ c ∈ o.code.val ++ o.data.val, (WasmPatch.fields o c).isSome) : WasmPatch.Files p object l where
  code := by
    intro f i j file g fixups at_ _ own hg hx
    obtain ⟨good, o, numbers, there, held, ranged⟩ := files f file at_
    have own : (if i < (WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size then none
      else some (i - (WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size)) = some j := own
    unfold WasmLink.Meaning.defined? at hg hx
    by_cases up : i < (WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size
    · rw [ite_eq_left up] at own; cases own
    rw [ite_eq_right up] at own hg hx
    cases own
    obtain ⟨c, here, same⟩ := chunk_at (say := fun (x : WasmLink.Function) fs => WasmLink.Plain.chunk x.body fs) ((List.map_map ..).symm.trans held.code) (by simpa using hg) (by simpa using hx)
    exact ⟨o, c, there, here, has_said (congrArg (·.bytes) same) (congrArg (·.fixups) same) (ranged c (List.mem_append_left _ (List.mem_of_getElem? here)))⟩
  data := by
    intro f s info body fixups h
    simp only [WasmLink.Meaning.Link.segment?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨file, at_, h⟩ := h
    split at h
    swap
    · cases h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨w, segment, d, data, fs, found, h⟩ := h
    cases h
    obtain ⟨good, o, numbers, there, held, ranged⟩ := files f file at_
    obtain ⟨c, here, same⟩ := chunk_at (say := fun (x : WasmLink.Data × WasmLink.Segment) fs => WasmLink.Plain.segment x.1 x.2 fs) (item := (d, info)) ((List.map_map ..).symm.trans held.data)
      (List.getElem?_zip_eq_some.mpr ⟨by simpa using data, by simpa using segment⟩) (by simpa using found)
    exact ⟨o, c, there, here, has_said (congrArg (·.bytes) same) (congrArg (·.fixups) same) (ranged c (List.mem_append_right _ (List.mem_of_getElem? here)))⟩

#print axioms files_said
end WasmPatchSaid
