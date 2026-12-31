import LayoutBinClassify
import PartialLoop
import MergeEligible

/-! Which sections the classification sends to the merged strings and constants. -/
open Aeneas Aeneas.Std Result PartialLoop
open bald_layout_bin_classify
namespace DecidedMerge
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The same header, in the translation of `is_mergeable`. -/
def headerOf (h : bald_elf_abi.Shdr) : _root_.bald_merge_eligibility.bald_elf_abi.Shdr :=
  ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩

private theorem same (h : bald_elf_abi.Shdr) (data : Slice Std.U8) (relocated : Bool) :
    bald_layout_bin_classify.bald_merge_eligibility.is_mergeable h data relocated = _root_.bald_merge_eligibility.is_mergeable (headerOf h) data relocated := by
  unfold bald_layout_bin_classify.bald_merge_eligibility.is_mergeable _root_.bald_merge_eligibility.is_mergeable
  unfold bald_layout_bin_classify.bald_elf_types.SHF_MERGE bald_layout_bin_classify.bald_elf_types.SHF_STRINGS bald_layout_bin_classify.bald_elf_types.SHF_WRITE
    bald_layout_bin_classify.bald_elf_types.SHF_TLS bald_layout_bin_classify.bald_elf_types.SHF_LINK_ORDER
  unfold _root_.bald_merge_eligibility.bald_elf_types.SHF_MERGE _root_.bald_merge_eligibility.bald_elf_types.SHF_STRINGS _root_.bald_merge_eligibility.bald_elf_types.SHF_WRITE
    _root_.bald_merge_eligibility.bald_elf_types.SHF_TLS _root_.bald_merge_eligibility.bald_elf_types.SHF_LINK_ORDER
  rfl

/-- The section has whole read-only entries and no relocations, by its own header and bytes, and the options allow it. -/
structure Accepts (walk : Walk) (obj : bald_input_types.ObjectFile) (i : Std.Usize) (h : bald_elf_abi.Shdr) (data : Slice Std.U8) : Prop where
  header : obj.sections.val[i.val]? = some h
  bytes : bald_input_types.ObjectFile.section_bytes obj i = ok (.Ok data)
  literal : bald_input_types.ObjectFile.relocation_count obj i = ok 0#usize
  entries : _root_.bald_merge_eligibility.Mergeable (headerOf h) data.val false
  merges : walk.naming.merge_sections = true
  replacing : walk.naming.replacing_script = false

/-- The caller proves `counted` by syntax alone. For another test of the count, Lean would unfold the machine numbers without end. -/
private theorem accepted {h : bald_elf_abi.Shdr} {data : Slice Std.U8} {n : Std.Usize} {relocated b : Bool} (judged : bald_layout_bin_classify.bald_merge_eligibility.is_mergeable h data relocated = ok b)
    (counted : relocated = (n != 0#usize)) (yes : b = true) :
    n = 0#usize ∧ _root_.bald_merge_eligibility.Mergeable (headerOf h) data.val false := by
  subst yes counted
  rw [same] at judged
  obtain ⟨b,ran,exact_⟩ := _root_.bald_merge_eligibility.mergeable_exact (headerOf h) data (n != 0#usize)
  rw [judged] at ran
  have m := exact_.mp (Result.ok_injective ran).symm
  have none_ : (n != 0#usize) = false := m.literal
  rw [none_] at m
  exact ⟨by simpa using none_,m⟩

private theorem never {e : core.result.Result Never anyhow.Error} {r : core.result.Result Decision anyhow.Error}
    (ran : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Decision (core.convert.FromSame anyhow.Error) e = ok r) : r ≠ .Ok .Merge := by
  rintro rfl
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at ran
  cases e with
  | Ok x => cases x
  | Err e => obtain ⟨_,_,ran⟩ := bound ran; cases Result.ok_injective ran

private theorem went {T : Type} {r : core.result.Result T anyhow.Error} {v : T} (ran : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  unfold core.result.Result.Insts.CoreOpsTry.branch at ran
  cases r with
  | Ok x => cases Result.ok_injective ran; rfl
  | Err e => cases Result.ok_injective ran

private theorem at_index {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (ran : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  rw [Slice.index_usize,Slice.getElem?_Usize_eq] at ran
  split at ran
  · simp at ran
  · rename_i y at_; cases Result.ok_injective ran; exact at_

private theorem either {α : Type} {c : Prop} [Decidable c] {a b : Result α} {post : α → Prop} (yes : c → Gives a post) (no : ¬c → Gives b post) : Gives (if c then a else b) post := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

/-- **Only such a section is merged.** -/
theorem decided {COMMON : Bool} (walk : Walk) (obj : bald_input_types.ObjectFile) (i : Std.Usize) (claims stack names warnings) :
    Gives (Walk.decide COMMON walk obj i claims stack names warnings) fun r => r.1 = .Ok .Merge → ∃ h data, Accepts walk obj i h data := by
  unfold Walk.decide
  refine Gives.step fun header read => ?_
  have read := at_index read
  repeat' first
    | (refine Gives.ret fun no => ?_; first | (cases no; done) | exact absurd no (never ‹_›))
    | refine Gives.step fun _ _ => ?_
    | refine either (fun _ => ?_) fun _ => ?_
    | split
  -- What is left is the branch that merges. Its hypotheses are the calls that lead there.
  have got := ‹bald_input_types.ObjectFile.section_bytes obj i = ok _›
  have judged := ‹bald_layout_bin_classify.bald_merge_eligibility.is_mergeable header _ _ = ok _›
  have replacing := ‹¬walk.naming.replacing_script = true›
  have count := ‹bald_input_types.ObjectFile.relocation_count obj i = ok _›
  obtain ⟨none_,entries⟩ := accepted judged (by with_reducible rfl) ‹_›
  exact Gives.ret fun _ => ⟨header,_,read,by rw [got]; exact congrArg ok (went ‹_›),by rw [count,none_],entries,‹walk.naming.merge_sections = true›,by simpa using replacing⟩

#print axioms decided
end DecidedMerge
