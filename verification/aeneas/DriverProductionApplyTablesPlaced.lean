import DriverProductionApplyTablesAllocated
import ContentPlaced
import BaldStage

/-! Join two catalog entries. Each has its own copy of the Rust types.
Copy every field of Job across, and compare section flags in order with
the parser. This is the fresh copy loop that calls placed_job. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
namespace DriverProductionApplyTables

namespace Copy
open bald_output_content_validate

abbrev Id := bald_output_content_validate.bald_input_types.InputSectionId
abbrev Job := bald_output_content_validate.bald_output_apply_types.Job
abbrev Output {σ : Type} [bald_output_content_validate.Foreign σ] := bald_output_content_validate.bald_layout_merge_types.OutputSection (σ := σ)
abbrev Buffer := ValidatedOutput

/-- The Rust type on both sides is bald_output_apply_types::Job. -/
def job (j : Job) : bald_output_apply_x86_64_section.bald_output_apply_types.Job :=
  ⟨⟨j.section.file, j.section.section⟩, ⟨j.output.start, j.output.len⟩, j.addr⟩

end Copy

variable {σ : Type} [Foreign σ] [ForeignCalls σ]
    {τ : Type} [bald_output_content_validate.Foreign τ]
    {υ : Type} [SharedTypes.Foreign υ]

/-- These are the only header data read by dispatch and Section.new. -/
def headers (f : File σ) (u : BaldStage.Parsed υ) : Prop :=
  f.obj.sections.val.map (·.sh_flags) = u.file.sections.val.map (·.sh_flags)

omit [ForeignCalls σ] in
theorem loaded {f : File σ} {u : BaldStage.Parsed υ} {bytes : ByteArray}
    {info : Relr.Elf.Objects.FileInfo} {i : Nat} {s : Relr.Elf.Objects.Section}
    (same : headers f u) (read : BaldStage.ReadsTables u bytes info)
    (at_i : info.sections[i]? = some s) (alloc : s.flags &&& 2 ≠ 0) :
    ∃ h, f.obj.sections.val[i]? = some h ∧ h.sh_flags.val = s.flags ∧ h.sh_flags &&& 2#u64 ≠ 0#u64 := by
  have at_s : info.sections.toList[i]? = some s := by simpa using at_i
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_s
  have valid : i < u.file.sections.val.length := by rw [read.sections.length_eq]; exact inside
  have parsed := List.Forall₂.get read.sections valid inside
  simp only [List.get_eq_getElem, is] at parsed
  have flags := congrArg (fun xs => xs[i]?) same
  simp only [List.getElem?_map, List.getElem?_eq_getElem valid, Option.map_some] at flags
  obtain ⟨h, here, eq⟩ := Option.map_eq_some_iff.mp flags
  refine ⟨h, here, by rw [eq, parsed.flags], ?_⟩
  intro zero
  apply alloc
  rw [← parsed.flags, ← eq, ← show (2#u64).val = 2 from rfl, ← UScalar.val_and, zero]
  rfl

/-- A successful placement for a loaded input gives the actual constructor
call used by apply_part, at every share base. The source size is the size
passed to placed_job. Placement selection and reading source bytes are
outside these two translations. -/
theorem placed {id : Copy.Id} {off size : Std.U64} {output : Copy.Output (σ := τ)}
    {out : Copy.Buffer} {j : Copy.Job}
    (place : bald_output_content_validate.placed_job id off size output out = ok (.Ok j))
    {o : SystemLink.Options} (static : o.static = true) (gnu : o.lazy = false)
    {l : bald_output_apply_types.RelocationLayout (σ := σ)} (calls : Queries l)
    (d : DeletionMap σ) {files : Slice (File σ)} {f : File σ}
    (file : files.val[id.file.val]? = some f)
    {u : BaldStage.Parsed υ} {bytes : ByteArray} {info : Relr.Elf.Objects.FileInfo}
    {s : Relr.Elf.Objects.Section} (same : headers f u) (read : BaldStage.ReadsTables u bytes info)
    (at_id : info.sections[id.section.val]? = some s) (alloc : s.flags &&& 2 ≠ 0)
    (resolution : bald_resolve_types.Resolution (σ := σ)) (src : Slice Std.U8)
    (length : src.val.length = size.val) (base : Std.Usize) :
    let view := snapshot o d files l
    ∃ S, Section.new false false (Copy.job j) f.obj resolution view src base = ok S ∧
      Initialized S view (Copy.job j) f base ∧
      view.files.val[S.job.section.file.val]? = some f.obj ∧
      S.job.section.section = id.section ∧ S.job.addr.val = output.addr.val + off.val ∧
      S.job.output.start.val = output.offset.val + off.val ∧ S.job.output.len.val = src.val.length ∧
      S.job.output.start.val + S.job.output.len.val ≤ out.len.val := by
  obtain ⟨identity, start, count, _, fits, addr⟩ := ContentPlaced.placed place
  subst id
  obtain ⟨h, here, _, bit⟩ := loaded same read at_id alloc
  obtain ⟨_, _, S, run, ready⟩ := allocated (j := Copy.job j) static gnu calls file here bit d resolution src base
  refine ⟨S, run, ready, ?_⟩
  rw [ready.job_eq]
  refine ⟨?_, rfl, addr, start, count.trans length.symm, fits⟩
  simp [snapshot, project, Copy.job, file]

#print axioms loaded
#print axioms placed

end DriverProductionApplyTables
