import MergeStageCalls
import MergeStageParts

/-! From Bald's files to the assumptions of `merged_of_calls` and `merged_of_grouped_calls` about the parts of the Lean linker. -/
open Aeneas Aeneas.Std Result
namespace bald_layout_bin_merge_finish
open bald_input_types (InputSectionId)
open _root_.bald_layout_bin_merge_names (Header)
open _root_.bald_layout_bin_merge_dedup (place)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (MergeInputId)
open LinkReference BaldStage LinkObjects
open LinkPlan hiding place

variable {σ : Type} [bald_output_apply_types.Foreign σ]

/-- `hs` are the headers of these merge inputs, sections of Bald's files that it accepted. An input shares the table of a representative with the same bytes and alignment. -/
structure FromFiles (us : List (Parsed σ)) (raw : List ByteArray) (inputs : List InputSectionId) (hs : List Header) (representatives : List MergeInputId) (shape : Nat → Bool × Nat) : Prop where
  /-- Bald lists a section once. -/
  distinct : inputs.Nodup
  each : ∀ (j : Nat) (x : InputSectionId) (H : Header), inputs[j]? = some x → hs[j]? = some H → ∃ f s u h got, IsSection raw x.file.val x.section.val f s ∧ us[x.file.val]? = some u ∧
    Merges u x.section.val h got f s ∧ H.data.val = got.val ∧ H.align.val = max 1 h.sh_addralign.val ∧ H.meta.flags.val = h.sh_flags.val ∧ shape j = (h.sh_flags.val &&& 32 != 0,h.sh_entsize.val)
  alike : ∀ (j : Nat) (r : MergeInputId) (H : Header), representatives[j]? = some r → hs[j]? = some H → ∃ H', hs[place r]? = some H' ∧ H'.data.val = H.data.val ∧ H'.align.val = H.align.val ∧
    shape (place r) = shape j

/-- The part has the alignment of its section: no script gives another one, it is no table of constructors like .ctors, and it is a power of two, which Bald's parser would round to. -/
structure Usual (p : Part) : Prop where
  legacy : LinkArrays.legacy p.name = none
  own : p.inputAlignment = none
  round : p.alignment = 0 ∨ ∃ k, p.alignment = 2^k

/-- `once`: every merge input has a part of its own. -/
theorem once_of_files {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {t : Target} {inputs hs representatives shape} (sees : Sees x d raw m t)
    (from_ : FromFiles us raw inputs hs representatives shape) (count : inputs.length = hs.length) {j j' : Nat} {x x' : InputSectionId} (hx : inputs[j]? = some x) (hx' : inputs[j']? = some x')
    (eq : m.section x.file.val x.section.val = m.section x'.file.val x'.section.val) : j = j' := by
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have lt' := (List.getElem?_eq_some_iff.mp hx').1
  obtain ⟨_,_,_,_,_,one,_⟩ := from_.each j x _ hx (List.getElem?_eq_getElem (by omega))
  obtain ⟨_,_,_,_,_,two,_⟩ := from_.each j' x' _ hx' (List.getElem?_eq_getElem (by omega))
  obtain ⟨a,b⟩ := section_once sees one two eq
  have same : x = x' := by
    obtain ⟨f,s⟩ := x
    obtain ⟨f',s'⟩ := x'
    rw [show f = f' from UScalar.eq_of_val_eq a,show s = s' from UScalar.eq_of_val_eq b]
  subst same
  exact (List.Nodup.getElem?_inj lt from_.distinct).mp (hx.trans hx'.symm)

/-- **`PartAt`: the part of the Lean linker is the merge input.** -/
theorem parts_of_files {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {t : Target} {inputs hs representatives shape} (sees : Sees x d raw m t) (reading : SameReading us raw)
    (from_ : FromFiles us raw inputs hs representatives shape) (count : inputs.length = hs.length) (every : representatives.length = hs.length) {j : Nat} {x : InputSectionId} (hx : inputs[j]? = some x)
    {p : Part} (mp : p ∈ t.job.parts) (id : p.block.id = m.section x.file.val x.section.val) (usual : Usual p) : PartAt representatives hs shape j p := by
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have hH := List.getElem?_eq_getElem (l := hs) (i := j) (by omega)
  have hr := List.getElem?_eq_getElem (l := representatives) (i := j) (by omega)
  obtain ⟨f,s,u,h,got,is,at_,merges,data,align,flags,shaped⟩ := from_.each j x _ hx hH
  obtain ⟨H',hH',data',align',shaped'⟩ := from_.alike j _ _ hr hH
  obtain ⟨plain,bytes,size,same,stride,al⟩ := part_known sees reading is at_ merges (List.mem_append_left _ mp) id
  obtain ⟨_,_,_,_,_,_,_,src⟩ := part_source sees is (List.mem_append_left _ mp) id
  have loaded := src.loaded
  refine ⟨plain,_,_,H',hr,hH,hH',?_,?_,?_,?_,?_⟩
  · rw [flags]
    have : h.sh_flags.val &&& 2 ≠ 0 := by rw [same]; exact loaded
    have two := Nat.and_two_pow h.sh_flags.val 1
    cases on : h.sh_flags.val.testBit 1 with
    | true => rfl
    | false => rw [on] at two; simp at two; exact absurd two this
  · rw [align',align,al usual.legacy usual.own usual.round]
  · rw [bytes,data',data]
  · rw [data',data]; exact size
  · rw [shaped',shaped,same,stride]

#print axioms once_of_files
#print axioms parts_of_files
end bald_layout_bin_merge_finish
