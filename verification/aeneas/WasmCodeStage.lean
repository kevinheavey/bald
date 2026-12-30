import WasmPatchFiles
import WasmCodePlaced

/-! Stage `Code` of the claim for a whole link: each function of an input that has a number is in the module under that number, with its
fields filled in. `Filling` has what comes from the earlier stages, `Files` what Bald's objects hold of the files, and `Listed` where
layout has put the functions. See clanker-docs/wasm-link-claim.md. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning
namespace WasmBody
variable {σ τ : Type} [bald_wasm_patch.Foreign σ] [bald_wasm_patch.Calls σ] [bald_wasm_image_code.Foreign τ] [bald_wasm_image_code.Calls τ]

/-- **The functions of the inputs that have a number,** by their places in the list that `emit` gets. The first `signatures` of them follow the
imports and `first` functions of the linker's own, and the others come after `middle` more of those. -/
def Listed (keys : List Key) (first middle signatures : Nat) (object : Nat → Nat) (l : Link) (im : Image) (out : WasmLink.Module) : Prop :=
  ∀ f i n, im.at (.func f i) = some n → ∃ file j, l.files[f]? = some file ∧ file.own .func i = some j ∧
    ∃ (q : Nat) (k : Key), keys[q]? = some k ∧ k.1.val = object f ∧ k.2.val = j ∧
      n = (importsOf out isFunc).size+(if q < signatures then first+q else first+middle+q)

/-- **Such a function is in a kept group and has a type, which the function under its number has too.** The first is for selection, the
rest for the reader and the function section. -/
def Typed (l : Link) (im : Image) (out : WasmLink.Module) : Prop :=
  ∀ f i n file, im.at (.func f i) = some n → l.files[f]? = some file → l.keeps f (.func i) = true ∧
    ∃ g type, defined? file.module isFunc file.module.functions i = some g ∧ typeAt file.module g.type = some type ∧
      ∀ h, defined? out isFunc out.functions n = some h → typeAt out h.type = some type

/-- A function has a list of fields. -/
theorem formed_code {o : WasmLink.ObjectFile} (h : WasmLink.WellFormed o) {i g} (hg : defined? o.module isFunc o.module.functions i = some g) :
    ∃ fixups, defined? o.module isFunc o.code i = some fixups := by
  unfold defined? at hg ⊢
  dsimp only at hg ⊢
  split at hg
  · cases hg
  · rename_i large
    rw [ite_eq_right large]
    exact ⟨_, Array.getElem?_eq_getElem (h.code ▸ (Array.getElem?_eq_some_iff.mp hg).1)⟩

omit [bald_wasm_patch.Calls σ] in
theorem code_chunk {p : bald_wasm_patch.Patcher} {oi ci : Std.Usize} {s} (h : bald_wasm_patch.Patcher.code p oi ci = ok s) :
    s.owner = oi ∧ ∃ o, p.inputs.objects.val[oi.val]? = some o ∧ o.code.val[ci.val]? = some s.chunk := by
  unfold bald_wasm_patch.Patcher.code at h
  unbind h with v, hv
  unbind h with o, ho
  unbind h with c, hc
  have : v = p.inputs.objects := by simpa [bald_wasm_patch.bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hv
  subst this
  rw [← same h]
  exact ⟨rfl, o, WasmPatch.at_ok ho, WasmPatch.at_ok hc⟩

variable {patcher : bald_wasm_image_code.bald_wasm_patch.Patcher → bald_wasm_patch.Patcher}
  {source : bald_wasm_image_code.bald_wasm_patch.PatchSource → bald_wasm_patch.PatchSource}
  {offsets : bald_wasm_image_code.bald_wasm_compress.compress.locations.Locations →
    bald_wasm_patch.bald_wasm_compress.compress.locations.Locations}

/-- **Stage `Code`.** If Bald's section reads as the bodies of the module, then every function of an input is as the claim asks. -/
theorem code_stage (linked : Linked patcher source offsets) (lengths : Lengths) {input : bald_wasm_image_code.Input} {base : Std.Usize} {c : ByteArray}
    (contents : Contents input base c) {first middle last} (around : Around input first middle last) {table}
    (plain : input.code_offsets = .Simple table) (none_ : ∀ v, bald_wasm_image_code.padding input.patcher = ok v → v.val = [])
    (bits : 2^34 ≤ Std.Usize.max) (low : base.val < 2^32)
    (whole : ∀ padded k, bald_wasm_image_code.Native.names_segments (host input padded base) k = ok false)
    {object : Nat → Nat} {l : Link} {k : Kept} {out : WasmLink.Module} {im : Image}
    (fill : Filling l k im (WasmPatch.records (patcher input.patcher) object)) (laid : WasmPatch.Laid (patcher input.patcher) object l out im (l.Uses im))
    (files : WasmPatch.Files (patcher input.patcher) object l)
    (listed : Listed input.functions.val first.length middle.length input.signature_prefix.val object l im out) (typed : Typed l im out)
    (read : WasmLink.Tables.codeSection.get c = .ok (out.functions.map (·.body))) : Code l im out := by
  intro f i n at_
  obtain ⟨file, j, hf, own, q, ⟨oi, ci⟩, key, same_, rfl, place⟩ := listed f i n at_
  obtain ⟨keep, g, type, hg, ht, as_⟩ := typed f i n file at_ hf
  obtain ⟨fixups, hx⟩ := formed_code (fill.files file (Array.mem_of_getElem? hf)).formed hg
  refine code_placed linked lengths contents around plain none_ bits low whole laid read ⟨file, g, type, fixups, hf, keep, hg, hx, ht, as_, q, oi, ci, key, place, ?_⟩
  intro s run
  obtain ⟨o, c, ho, hc, bytes, read⟩ := files.body fill at_ hf keep own hg hx same_.symm
  obtain ⟨rfl, o', ho', hc'⟩ := code_chunk run
  cases ho.symm.trans ho'
  cases hc.symm.trans hc'
  exact ⟨bytes, read⟩

#print axioms code_stage
end WasmBody
