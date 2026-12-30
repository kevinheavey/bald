import MergeStageGiant
import MergeHeaderRead

/-! The headers that `read_header` returns for sections that Bald merges. With them, `FromFiles` and `Fit` say nothing that has to be assumed of a header. -/
open Aeneas Aeneas.Std Result
namespace bald_layout_bin_merge_finish
open bald_input_types (InputSectionId)
open _root_.bald_layout_bin_merge_names (Header)
open _root_.bald_layout_bin_merge_dedup (place small_size read_header_sound geometry_plain)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (MergeInputId)
open LinkReference BaldStage LinkObjects
open LinkPlan hiding place

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ]

/-- The same header, as `merge_names` has it. Its translation doesn't have the body of `read_header`. -/
structure SameHeader (H : Header) (H' : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.Header) : Prop where
  flags : H.meta.flags = H'.meta.flags
  mbind : H.meta.mbind = H'.meta.mbind
  align : H.align = H'.align
  size : H.size = H'.size
  data : H.data = H'.data

/-- The shape of merge input `j`: whether it has strings, and the size of its units. -/
def shapeOf (us : List (Parsed σ)) (inputs : List InputSectionId) (j : Nat) : Bool × Nat :=
  match inputs[j]?.bind fun x => (us[x.file.val]?).bind fun u => u.file.sections.val[x.section.val]? with
  | some h => (h.sh_flags.val &&& 32 != 0,h.sh_entsize.val)
  | none => (false,0)

/-- The merge inputs are sections that Bald accepts, each listed once, and `hs` are their headers. -/
structure ReadHeaders (us : List (Parsed σ)) (raw : List ByteArray) (files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))) (inputs : List InputSectionId) (hs : List Header) : Prop where
  distinct : inputs.Nodup
  count : inputs.length = hs.length
  taken : ∀ x ∈ inputs, ∃ f s u h got, IsSection raw x.file.val x.section.val f s ∧ us[x.file.val]? = some u ∧ Merges u x.section.val h got f s ∧
    -- The claim is not about GNU MBIND sections.
    h.sh_flags &&& _root_.bald_layout_bin_merge_dedup.bald_layout_mbind.FLAG = 0#u64
  objects : ∀ (k : Nat) (u : Parsed σ), us[k]? = some u → ∃ o, files.val[k]? = some o ∧ SameFile o u
  read : ∀ (j : Nat) (x : InputSectionId) (H : Header), inputs[j]? = some x → hs[j]? = some H → ∃ storage naming H',
    _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.read_header storage files ⟨x.file,x.section⟩ naming = ok (.Ok H') ∧ SameHeader H H'

theorem header_facts {us : List (Parsed σ)} {raw : List ByteArray} {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {inputs hs} (r : ReadHeaders us raw files inputs hs)
    {j : Nat} {x : InputSectionId} {H : Header} (hx : inputs[j]? = some x) (hH : hs[j]? = some H) : ∃ f s u h got, IsSection raw x.file.val x.section.val f s ∧ us[x.file.val]? = some u ∧
      Merges u x.section.val h got f s ∧ H.data = got ∧ H.align.val = max 1 h.sh_addralign.val ∧ H.meta.flags = h.sh_flags ∧ H.size = h.sh_size ∧ H.meta.mbind = 0#u32 := by
  obtain ⟨f,s,u,h,got,is,at_,merges,flat⟩ := r.taken x (List.mem_of_getElem? hx)
  obtain ⟨storage,naming,H',ran,same⟩ := r.read j x H hx hH
  obtain ⟨o,file,of_⟩ := r.objects _ u at_
  obtain ⟨o',h',file',here',is'⟩ := read_header_sound storage files ⟨x.file,x.section⟩ naming _ ran H' rfl
  cases file.symm.trans file'
  have here : o.sections.val[(x.section : Std.U32).val]? = some (header_of h) := by rw [of_.sections,List.getElem?_map,merges.header]; rfl
  cases here.symm.trans here'
  obtain ⟨align,geo,most⟩ := geometry_plain (i := UScalar.cast .Usize (x.section : Std.U32)) of_.plain (by rw [small_size]; exact here)
  have bytes := bytes_same (i := UScalar.cast .Usize (x.section : Std.U32)) of_ (by rw [small_size]; exact merges.header) merges.bytes
  have g := Result.ok_injective (geo.symm.trans is'.geometry)
  have b := Result.ok_injective (bytes.symm.trans is'.bytes)
  simp only [Prod.mk.injEq] at g
  simp only [core.result.Result.Ok.injEq] at b
  exact ⟨f,s,u,h,got,is,at_,merges,by rw [same.data,b],by rw [same.align,← g.2,most]; exact Nat.max_comm _ _,by rw [same.flags,is'.flags]; rfl,by rw [same.size,← g.1]; rfl,by rw [same.mbind]; exact is'.mbind flat⟩

/-- **The headers are those of the files.** Every input that shares a table has the bytes, alignment and shape of its representative (`alike`). -/
theorem files_of_headers {us : List (Parsed σ)} {raw : List ByteArray} {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {inputs hs} (r : ReadHeaders us raw files inputs hs)
    {representatives : List MergeInputId} (alike : ∀ (j : Nat) (r : MergeInputId) (H : Header), representatives[j]? = some r → hs[j]? = some H → ∃ H', hs[place r]? = some H' ∧ H'.data.val = H.data.val ∧
      H'.align.val = H.align.val ∧ shapeOf us inputs (place r) = shapeOf us inputs j) : FromFiles us raw inputs hs representatives (shapeOf us inputs) := by
  refine ⟨r.distinct,fun j x H hx hH => ?_,alike⟩
  obtain ⟨f,s,u,h,got,is,at_,merges,data,align,flags,_⟩ := header_facts r hx hH
  exact ⟨f,s,u,h,got,is,at_,merges,by rw [data],align,by rw [flags],by simp [shapeOf,hx,at_,merges.header]⟩

/-- They are as `merge_names` and the routes need them. -/
theorem fit_of_headers {us : List (Parsed σ)} {raw : List ByteArray} {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {inputs hs} (r : ReadHeaders us raw files inputs hs) :
    ∀ H ∈ hs, Fit H := fun H mH => by
  obtain ⟨j,hH⟩ := List.mem_iff_getElem?.mp mH
  have hx := List.getElem?_eq_getElem (l := inputs) (i := j) (by rw [r.count]; exact (List.getElem?_eq_some_iff.mp hH).1)
  obtain ⟨f,s,u,h,got,_,_,merges,data,align,_,size,flat⟩ := header_facts r hx hH
  obtain ⟨_,long⟩ := stored_exact ⟨merges.type.2.1,merges.type.1⟩ merges.inside merges.bytes
  obtain ⟨k,pow⟩ := merges.round
  refine ⟨⟨k,by rw [align,Nat.max_comm]; exact pow⟩,by rw [data,size,long],fun none_ => ?_,flat⟩
  have := merges.accepted.size.1
  rw [List.length_map,← data,none_] at this
  exact absurd this (Nat.lt_irrefl 0)

#print axioms header_facts
#print axioms files_of_headers
#print axioms fit_of_headers
end bald_layout_bin_merge_finish
