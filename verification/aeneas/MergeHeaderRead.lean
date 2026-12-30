import MergeHeader

/-! What `read_header` returns is about the section that it was asked for. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
open bald_layout_bin_merge_names
variable {σ : Type} [Foreign σ]

/-- A header of this section, whose bytes and geometry the file gives. -/
structure HeaderOf (o : bald_input_types.ObjectFile (σ := σ)) (i : Std.Usize) (h : bald_elf_abi.Shdr) (H : Header) : Prop where
  flags : H.meta.flags = h.sh_flags
  kind : H.meta.kind = h.sh_type
  /-- Only the flag SHF_GNU_MBIND gives an identity, and only in GNU mode. -/
  mbind : h.sh_flags &&& bald_layout_mbind.FLAG = 0#u64 → H.meta.mbind = 0#u32
  geometry : o.section_geometry i = ok (H.size,H.align)
  bytes : o.section_bytes i = ok (.Ok H.data)

theorem indexed_at {T : Type} {s : Slice T} {i : Std.Usize} : Gives (s.index_usize i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y at_
    cases Result.ok_injective ran
    exact at_

/-- **`read_header` reads the section that it was asked for.** -/
theorem read_header_sound (storage) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (input : bald_input_types.InputSectionId) (naming) :
    Gives (read_header storage files input naming) fun r => ∀ H, r = .Ok H → ∃ o h, files.val[(input.file : Std.U32).val]? = some o ∧ o.sections.val[(input.section : Std.U32).val]? = some h ∧
      HeaderOf o (UScalar.cast .Usize (input.section : Std.U32)) h H := by
  unfold read_header
  refine Gives.step fun _ a => Gives.step fun _ b => Gives.step fun o at_ => Gives.step fun _ c => Gives.step fun _ d => Gives.step fun h here => ?_
  cases Result.ok_injective a
  cases Result.ok_injective b
  cases Result.ok_injective c
  cases Result.ok_injective d
  have at_ := indexed_at _ at_
  have here := indexed_at _ here
  rw [small_size] at at_ here
  have rest (identity : Std.U32) (known : h.sh_flags &&& bald_layout_mbind.FLAG = 0#u64 → identity = 0#u32) (text : Slice Std.U8) : Gives (do
      let (size,align) ← bald_input_types.ObjectFile.section_geometry o (UScalar.cast .Usize input.section)
      let r ← bald_input_types.ObjectFile.section_bytes o (UScalar.cast .Usize input.section)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (⟨text,⟨h.sh_flags,h.sh_type,identity⟩,align,size,val⟩ : Header))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Header (core.convert.FromSame anyhow.Error) residual) fun r => ∀ H, r = .Ok H →
          ∃ o h, files.val[(input.file : Std.U32).val]? = some o ∧ o.sections.val[(input.section : Std.U32).val]? = some h ∧ HeaderOf o (UScalar.cast .Usize (input.section : Std.U32)) h H := by
    refine Gives.step fun g geo => Gives.step fun r bytes => ?_
    cases r with
    | Ok b =>
      refine Gives.step fun cf turned => ?_
      cases Result.ok_injective turned
      refine Gives.ret fun H is => ?_
      cases is
      exact ⟨o,h,at_,here,rfl,rfl,known,geo,bytes⟩
    | Err e =>
      refine Gives.step fun cf turned => ?_
      cases Result.ok_injective turned
      intro r ran H is
      subst is
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
  refine Gives.step fun mbind flagged => ?_
  cases mbind with
  | false => exact Gives.step fun _ _ => rest _ (fun _ => rfl) _
  | true =>
    have marked : ¬ h.sh_flags &&& bald_layout_mbind.FLAG = 0#u64 := by
      split at flagged
      · simp at flagged
      · simpa [lift] using flagged
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun b _ => ?_
    cases b with
    | true => exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun _ no => by cases no
    | false => exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => rest _ (fun no => absurd no marked) _

/-- The geometry of a section that is not compressed -/
theorem geometry_plain {o : bald_input_types.ObjectFile (σ := σ)} {i : Std.Usize} {h : bald_elf_abi.Shdr} (plain : o.decompressed = none) (at_ : o.sections.val[i.val]? = some h) :
    ∃ align, o.section_geometry i = ok (h.sh_size,align) ∧ align.val = max h.sh_addralign.val 1 := by
  refine ⟨core.cmp.impls.OrdU64.max h.sh_addralign 1#u64,?_,max_value _ _⟩
  have found : o.sections.index_usize i = ok h := by
    unfold Slice.index_usize
    rw [show o.sections[i]? = some h from at_]
  unfold bald_input_types.ObjectFile.section_geometry
  rw [plain]
  simp only [found,bind_ok,lift]

#print axioms read_header_sound
end bald_layout_bin_merge_dedup
