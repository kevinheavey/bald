import ApplyImage
import SystemLinkOptions

/-! The fresh, fixed-address x86-64 copy path, before any basic-block
relaxation. The catalog starts at Section.new. The equations in snapshot
specify the caller interface, not a translation of Layout or from_layout.
The fields outside this interface (including the GOT and TLS addresses)
are arbitrary. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_input_types bald_output_apply_types
namespace DriverProductionApplyTables

variable {σ : Type} [Foreign σ]

/-- A common index for the two rows pushed together by bald-layout-assign.
No condition on the value or bits of any symbol. -/
structure File (σ : Type) [Foreign σ] where
  obj : ObjectFile (σ := σ)
  symbols : Slice (Std.U64 × Std.U8)

def project {α β : Type} (f : α → β) (s : Slice α) : Slice β :=
  .from (s.val.map f) (by simp)

def File.values (f : File σ) := project Prod.fst f.symbols
def File.flags (f : File σ) := project Prod.snd f.symbols

/-- The two methods of Deletions used by new are is_empty and get
on the same map (bald-layout-placement). That map is opaque here.
Require their representation law, including for nonempty maps. -/
structure DeletionMap (σ : Type) [Foreign σ] [ForeignCalls σ] where
  make : std.collections.hash.map.HashMap InputSectionId (bald_layout_placement.SectionDels (σ := σ)) →
    bald_layout_placement.Deletions (σ := σ)
  empty : ∀ m, bald_layout_placement.Deletions.is_empty (make m) = m.is_empty
  read : ∀ m key, bald_layout_placement.Deletions.section (make m) key =
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket InputSectionId)
      InputSectionId.Insts.CoreCmpEq m key

variable [ForeignCalls σ]

/-- Assignment starts with default branch routes and flips. On x86-64
without optimize_bb_jumps the layout passes in default deletions.
No DynInfo means UnappliedPlaces::of returns None before the filter
in bald-output-content, for either apply_dynamic_relocs setting. -/
def snapshot (o : SystemLink.Options) (d : DeletionMap σ) (files : Slice (File σ))
    (l : RelocationLayout (σ := σ)) : RelocationLayout (σ := σ) :=
  { l with
    arch := .X86_64
    files := project File.obj files
    values := project File.values files
    symbol_flags := project File.flags files
    shared := o.kind == .shared
    pie := o.kind.pic
    lld := o.lazy
    dynamic := if o.static then none else l.dynamic
    unapplied := if o.static then none else l.unapplied
    branch_routes := none
    deletions := d.make ⟨[]⟩
    x86_jump_flips := ⟨[]⟩ }

/-- Only termination of the external calls matters. In particular no
assumption about the existence of TLS or about which sections folded. -/
structure Queries (l : RelocationLayout (σ := σ)) : Prop where
  folded : ∃ b, bald_folded_sections.FoldedSections.is_empty l.icf_folded = ok b
  dtp : ∃ x, bald_output_apply_routing.tls.DtpRelocations.new (σ := σ) .X86_64 = ok x

structure Returns (l : RelocationLayout (σ := σ)) : Prop extends Queries l where
  tomb : ∀ (obj : ObjectFile (σ := σ)) (i : Std.U32),
    ∃ x, bald_output_apply_routing.discarded.tombstone obj i l.dead_reloc false = ok x

variable {o : SystemLink.Options} {d : DeletionMap σ} {files : Slice (File σ)}
    {l : RelocationLayout (σ := σ)} {f : File σ} {j : Job}

/-- Both tables and the copy worker's object come from one file index.
The section index is bounded by the header walk in copy.rs. -/
theorem tables (static : o.static = true) (gnu : o.lazy = false) (calls : Returns l)
    (file : files.val[j.section.file.val]? = some f)
    (header : j.section.section.val < f.obj.sections.val.length) (d : DeletionMap σ) :
    let view := snapshot o d files l
    view.files.val[j.section.file.val]? = some f.obj ∧
      Apply.Tables j f.obj view f.values f.flags := by
  have exec : o.kind = .exec := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp static).1)
  refine ⟨?_, ?_, ?_, gnu, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, calls.folded, calls.dtp, ?_⟩
  · simp [snapshot, project, file]
  · change (o.kind == .shared) = false
    rw [exec]; rfl
  · change o.kind.pic = false
    rw [exec]; rfl
  · simp [snapshot, static]
  · simp [snapshot, static]
  · exact (d.empty ⟨[]⟩).trans rfl
  · exact (d.read ⟨[]⟩ j.section).trans rfl
  · rfl
  · rw [Apply.number]; exact header
  · simp [snapshot, project, file, File.values]
  · simp [snapshot, project, file, File.flags]
  · simp [File.values, File.flags, project]
  · simpa only [snapshot, gnu] using calls.tomb f.obj j.section.section

#print axioms tables

/-- The caller chooses MERGE_FIRST from the header. -/
def mergeFirst (l : RelocationLayout (σ := σ)) (flags : Std.U64) : Bool :=
  l.many_merge_frags && (flags &&& 2#u64 == 0#u64)

/-- Preserve both row projections for subsequent symbol lookup. -/
structure Initialized (S : Section (σ := σ)) (view : RelocationLayout (σ := σ))
    (job : Job) (row : File σ) (base : Std.Usize) : Prop extends Apply.Settled S where
  job_eq : S.job = job
  layout_eq : S.layout = view
  base_eq : S.base = base
  values : S.values = row.values
  flags : S.symbol_flags.val = row.flags.val

theorem initialized (static : o.static = true) (gnu : o.lazy = false) (calls : Returns l)
    (file : files.val[j.section.file.val]? = some f)
    (header : j.section.section.val < f.obj.sections.val.length)
    (d : DeletionMap σ) (resolution : bald_resolve_types.Resolution (σ := σ))
    (src : Slice Std.U8) (base : Std.Usize) (M : Bool) :
    let view := snapshot o d files l
    ∃ S, Section.new M view.lld j f.obj resolution view src base = ok S ∧ Initialized S view j f base := by
  obtain ⟨_, t⟩ := tables static gnu calls file header d
  obtain ⟨S, run, settled, job, layout, start, values, flags⟩ :=
    Apply.new_settled M j f.obj resolution _ src base t
  refine ⟨S, ?_, settled, job, layout, start, values, ?_⟩
  · rw [t.gnu]; exact run
  · rw [flags, List.take_of_length_le (by simp [File.values, File.flags, project])]

#print axioms initialized

end DriverProductionApplyTables
