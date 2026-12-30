import MergeStageInputs
import MergeCutExists

/-! What the route for giant links needs of the merge inputs (`Grouped_`), from Bald's files. Its crates are translated on their own, so they have a type of their own for a file. -/
open Aeneas Aeneas.Std Result
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
open bald_input_types (InputSectionId)
open _root_.bald_layout_bin_merge_names (Header)
open _root_.bald_layout_bin_merge_dedup (Hashable Mergeable Cut cut_exists zeroAt small_size)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (MergeInputId)
open LinkReference BaldStage LinkObjects
open LinkPlan hiding place

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ]

/-- The same header in the other translation. -/
def header_of (h : bald_output_apply_types.bald_elf_abi.Shdr) : _root_.bald_layout_bin_merge_dedup.bald_elf_abi.Shdr :=
  ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩

/-- The same file in the other translation, as far as the scan reads it. No section is compressed. -/
structure SameFile (o : _root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ)) (u : Parsed σ) : Prop where
  data : o.data = u.file.data
  sections : o.sections.val = u.file.sections.val.map header_of
  plain : o.decompressed = none

theorem stored_same (d : Slice Std.U8) (h : bald_output_apply_types.bald_elf_abi.Shdr) :
    _root_.bald_layout_bin_merge_dedup.bald_input_types.stored d (header_of h) = bald_output_apply_types.bald_input_types.stored d h := by
  unfold _root_.bald_layout_bin_merge_dedup.bald_input_types.stored bald_output_apply_types.bald_input_types.stored header_of
  rfl

theorem bytes_same {o : _root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ)} {u : Parsed σ} (same : SameFile o u) {i : Std.Usize} {h} (at_ : u.file.sections.val[i.val]? = some h) {got}
    (ran : bald_output_apply_types.bald_input_types.stored u.file.data h = ok got) : o.section_bytes i = ok (.Ok got) := by
  have found : o.sections[i]? = some (header_of h) := by
    show o.sections.val[i.val]? = _
    rw [same.sections,List.getElem?_map,at_]; rfl
  unfold _root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile.section_bytes
  rw [same.plain]
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,found,bind_ok]
  rw [same.data,stored_same,ran,bind_ok]

theorem size_same {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {id : _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId} {o} {u : Parsed σ}
    (file : files.val[id.file.val]? = some o) (same : SameFile o u) {h} (at_ : u.file.sections.val[id.section.val]? = some h) :
    _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size files id = ok h.sh_size := by
  have index {T : Type} (s : Slice T) (x : Std.U32) {y : T} (at_ : s.val[x.val]? = some y) : s.index_usize (UScalar.cast .Usize x) = ok y := by
    unfold Slice.index_usize
    rw [show s[(UScalar.cast .Usize x : Std.Usize)]? = some y by show s.val[(UScalar.cast .Usize x : Std.Usize).val]? = _; rw [small_size]; exact at_]
  unfold _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size
  simp only [_root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId.impl.file,_root_.bald_layout_bin_merge_dedup.bald_input_types.FileId.index,
    _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId.impl.section,_root_.bald_layout_bin_merge_dedup.bald_input_types.SectionId.index,bind_ok]
  rw [index files id.file file,bind_ok,index o.sections id.section (y := header_of h) (by rw [same.sections,List.getElem?_map,at_]; rfl),bind_ok]
  rfl

/-- **`Grouped_` for a link whose merge inputs have less than 128 MiB**, `ids` in the types of `scan`. -/
theorem grouped_of_files {us : List (Parsed σ)} {raw : List ByteArray} {inputs hs representatives shape} (hashable : Hashable (σ := τ)) (from_ : FromFiles us raw inputs hs representatives shape)
    (count : inputs.length = hs.length) {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {ids : Slice _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId}
    (ids_ : ids.val = inputs.map fun x => ⟨x.file,x.section⟩) (files_ : ∀ (k : Nat) (u : Parsed σ), us[k]? = some u → ∃ o, files.val[k]? = some o ∧ SameFile o u)
    (headers : ∀ h ∈ hs, Fit h ∧ h.align.val < 2^32) (bytes : (hs.map (·.data.val.length)).sum < 2^27) : ∃ scans, Grouped_ (τ := τ) hs files ids scans shape := by
  classical
  have one (i : Nat) (H : Header) (hH : hs[i]? = some H) : ∃ id strings unit st, ids.val[i]? = some id ∧ Mergeable files id H.data strings unit ∧ shape i = (strings,unit.val) ∧
      Cut (σ := τ) H.data.val strings unit.val true st H.data.val.length ∧ ∃ z, _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size files id = ok z ∧ z.val < 2^32 := by
    have li := (List.getElem?_eq_some_iff.mp hH).1
    have hx := List.getElem?_eq_getElem (l := inputs) (i := i) (by omega)
    obtain ⟨f,s,u,h,got,is,at_,merges,data,_,_,shaped⟩ := from_.each i _ H hx hH
    obtain ⟨o,file,same⟩ := files_ _ u at_
    have few : got.val.length < 2^27 := by
      rw [← data]
      exact Nat.lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun h : Header => h.data.val.length) (List.mem_of_getElem? hH))) bytes
    have plain := (⟨merges.type.2.1,merges.type.1⟩ : h.sh_type.val ≠ 8 ∧ h.sh_type.val ≠ 0)
    obtain ⟨_,size⟩ := stored_exact plain merges.inside merges.bytes
    have acc := merges.accepted
    have len : (got.val.map (·.val)).length = got.val.length := List.length_map _
    have full := acc.size
    rw [len] at full
    have most : h.sh_entsize.val ≤ got.val.length := by
      by_contra no
      rw [Nat.mod_eq_of_lt (by omega)] at full
      omega
    have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    have unit : (UScalar.cast .Usize h.sh_entsize : Std.Usize).val = h.sh_entsize.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (m := 2^32) (by omega) (Nat.pow_le_pow_right (by decide) ?_))
      have := System.Platform.numBits_eq
      simp only [UScalarTy.numBits]
      omega
    have strings : ((h.sh_flags.bv &&& 32#64) != 0#64) = (h.sh_flags.val &&& 32 != 0) := by
      rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,not_iff_not,← BitVec.toNat_inj]
      rfl
    have ends : (h.sh_flags.val &&& 32 != 0) = true → zeroAt got.val h.sh_entsize.val (got.val.length - h.sh_entsize.val) := fun yes j lt => by
      have := acc.ends (by simpa using yes)
      rw [len,← List.map_drop] at this
      have inside : got.val.length - h.sh_entsize.val + j < got.val.length := by omega
      rw [List.getElem?_eq_getElem inside]
      refine congrArg some (UScalar.eq_of_val_eq ?_)
      exact this _ (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨j,by rw [List.getElem?_drop,List.getElem?_eq_getElem inside]⟩))
    obtain ⟨st,cut⟩ := cut_exists (σ := τ) hashable true acc.some_ full.2 (by omega) ends
    have H_ : H.data = got := Slice.ext _ _ data
    rw [H_]
    refine ⟨⟨inputs[i].file,inputs[i].section⟩,_,UScalar.cast .Usize h.sh_entsize,st,by rw [ids_,List.getElem?_map,hx]; rfl,⟨⟨o,header_of h,file,?_,?_,rfl,rfl⟩,?_,?_,?_,?_,fun yes => ?_,?_⟩,?_,?_,
      h.sh_size,size_same file same merges.header,by omega⟩
    · rw [same.sections,List.getElem?_map,merges.header]; rfl
    · exact bytes_same same (by rw [small_size]; exact merges.header) merges.bytes
    · rw [unit]; exact acc.some_
    · exact full.1
    · omega
    · rw [unit]; exact full.2
    · rw [unit]; exact ends (by rw [← strings]; exact yes)
    · omega
    · rw [shaped,unit,← strings]; rfl
    · rw [unit]
      show Cut (σ := τ) got.val ((h.sh_flags.bv &&& 32#64) != 0#64) _ _ _ _
      rw [strings]; exact cut
  have all (i : Nat) : ∃ st, ∀ H, hs[i]? = some H → ∃ id strings unit, ids.val[i]? = some id ∧ Mergeable files id H.data strings unit ∧ shape i = (strings,unit.val) ∧
      Cut (σ := τ) H.data.val strings unit.val true st H.data.val.length ∧ ∃ z, _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size files id = ok z ∧ z.val < 2^32 := by
    cases hH : hs[i]? with
    | none => exact ⟨[],fun _ no => by cases no⟩
    | some H =>
      obtain ⟨id,strings,unit,st,h⟩ := one i H hH
      exact ⟨st,fun _ eq => by cases eq; exact ⟨id,strings,unit,h⟩⟩
  choose scans each using all
  exact ⟨scans,headers,by rw [ids_,List.length_map,count],each,bytes⟩

#print axioms grouped_of_files
end bald_layout_bin_merge_finish
