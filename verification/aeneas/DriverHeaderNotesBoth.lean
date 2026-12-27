import DriverHeaderNotesBothProjection
import DriverHeaderTailRows
import DriverHeaderTailInputs

/-! The content projector, the note call and the delivered header trace
share one Work. The two sites of the outer writers are certified when
reached. This does not run the preceding veneer or symbol jobs. -/
namespace DriverHeaderNotesBoth
open Aeneas Aeneas.Std Result DriverHeaderTail DriverNoteCopy DriverProductionExtent
open HeaderHandover (Layout)
open HeaderStage (Work)
open Control_bald_output_content
open LinkReference LinkReference.Equivalence DriverPositiveExample
open BaldStage (bytesOf)
open DriverDeliveredHeaders LinkRoutes DriverWriters
open scoped DriverStaticRows

variable {μ δ : Type} [bald_output_apply_types.Foreign μ] [bald_output_header_layout.Foreign δ]
    {l : Layout (σ := δ)} {g : GlobalsOf δ} {strip : Bool}
    {x : BaldStage.Program μ} {s : BaldStage.Sections} {w : Work}

/-- The MIR decoder must identify the note input actually consumed,
not just a different vector with the same number of notes. -/
structure Consumes (l : Layout (σ := δ)) (w : Work) : Prop where
  arch : l.target.arch = .X86_64
  decoded : ∀ property size, fromLayout l property size arch = some (ok w.notes)
  own : l.sections.linker_contents.deref = w.own
  copy : DriverHeaderNote.Copy l w.notes
  ordinary : DriverHeaderNote.Ordinary w.notes
  id : w.notes.build_id = none

/-- A changed consumer cannot reuse the same producer certificate. -/
theorem Consumes.reject (h : Consumes l w) {other : Work}
    (diff : w.notes ≠ other.notes) : ¬ Consumes l other := by
  let property : Property (δ := δ) → NoteBytes.Property := fun _ => ⟨0#u32,0#u32,0#u32,.Empty,0#u64⟩
  let size : BuildId → Usize := fun _ => 0#usize
  intro k
  have eq := (h.decoded property size).symm.trans (k.decoded property size)
  exact diff (by simpa using eq)

theorem consumes {z : Sized} {p : Payload δ} {cfg n} (arch : l.target.arch = .X86_64)
    (joined : Joined cfg s (work l g strip z p) n) : Consumes l (work l g strip z p) := by
  refine ⟨arch,?_,linkerContents l,DriverHeaderTail.copy p,joined.ordinary,joined.id⟩
  intro f len
  rw [projection,← (independent (l := l) (p := p) joined.ordinary joined.id (payload f len)).2]
  rfl

variable (ν : Type) [bald_output_notes.Foreign ν]

theorem Consumes.write (h : Consumes l w) (out : Image) :
    bald_output_notes.write_notes (σ := ν) out w.notes w.own = ok out ∧
    bald_output_notes.notes (σ := ν) w.notes w.own = ok (alloc.vec.Vec.new NoteBytes.Piece) :=
  ⟨unchanged ν _ _ h.ordinary h.id,DriverHeaderNote.empty ν h.ordinary h.id _⟩

/-- After removing the empty note call, the front reads the exact
post-veneer slice. Both later store lists and the direct section calls
are preserved in both directions. -/
theorem Consumes.eliminate (h : Consumes l w) {cfg n} (joined : Joined cfg s w n)
    (property size) (par : Par) (out after : Image) (sym ns ts hs : Stores) :
    let old := out.bytes.ptr
    (fromLayout l property size h.arch = some (ok w.notes) ∧
     bald_output_notes.write_notes (σ := ν) out w.notes l.sections.linker_contents.deref = ok after ∧
     Projected ν DriverStaticRows.Bound par w after.bytes.ptr sym ns ts hs) ↔
    after = out ∧ ns = [] ∧
    ∃ mid filled symbols last : Slice U8,
      bald_output_program_headers.write_elf_headers par old w.layout w.shoff w.shnum = ok (.Ok (),mid) ∧
      bytesOf filled = LinkRoutes.write (bytesOf mid) sym ∧
      symbols.val = filled.val.drop w.base.val ∧
      @bald_output_section_headers.write DriverStaticRows.Direct DriverStaticRows.direct
        symbols w.base w.tail w.plan w.tables = ok (.Ok (),last) ∧
      ts = sym ++ emit w.plan.shstrtab_off.val (octets (last.val.drop (w.plan.shstrtab_off.val - w.base.val))) ∧
      hs = emit 0 (octets (mid.val.take (64 + 56 * w.layout.phnum.val))) := by
  let _ := DriverStaticRows.direct
  dsimp only
  rw [h.decoded, h.own, (h.write ν out).1]
  simp only [true_and, Result.ok.injEq, eq_comm (a := out)]
  apply and_congr_right
  rintro rfl
  exact (DriverStaticRows.projected joined.static joined.shaped par).trans
    (DriverHeaderNote.projected ν h.ordinary h.id)

/-- On the stripped branch use the PC caller itself. On the other
branch use the same reached projection with its own parsed job. -/
theorem dispatch (source : Source strip x s l g) (property size) (out : Image) :
    Control.path fn_project data_fn_project = some Control.operands ∧ Control.Handoff ∧
    ∃ y, fromLayout l property size source.src.arch = some (ok y) ∧
      DriverHeaderNote.Copy l y ∧ DriverHeaderNote.Ordinary y ∧ y.build_id = none ∧
      bald_output_notes.write_notes (σ := ν) out y l.sections.linker_contents.deref = ok out := by
  cases strip with
  | true =>
    obtain ⟨_,_,_,_,pair,caller,callee⟩ := source.read
    exact DriverNoteCopy.pc ν pair caller callee source.same source.src property size out
  | false =>
    exact DriverNoteCopy.reached ν (domain false) source.read.direct
      (DriverHeaderNote.handed (domain false) (hands false) source.same) source.src property size out

/-- Transport all payload choices only after proving the metadata empty. -/
theorem align (source : Source strip x s l g) (z : Sized) (p : Payload δ)
    (property size) (out : Image) :
    let w := work l g strip z p
    Control.path fn_project data_fn_project = some Control.operands ∧ Control.Handoff ∧
    Consumes l w ∧
    fromLayout l property size source.src.arch = some (ok w.notes) ∧
    z.work (request l g strip) w.notes l.sections.linker_contents.deref (elf l) = w ∧
    bald_output_notes.write_notes (σ := ν) out w.notes w.own = ok out := by
  obtain ⟨path,calls,y,run,copy,ordinary,id,written⟩ := dispatch ν source property size out
  obtain rfl : y = notes l (payload property size) := by
    simpa using run.symm.trans (projection l property size source.src.arch)
  have same := fun q => (independent ordinary id q).2
  have all (f len) : fromLayout l f len source.src.arch = some (ok (notes l p)) := by
    rw [projection,(same (payload f len)).symm,same p]
  rw [same p] at copy ordinary id written
  rw [linkerContents] at written
  refine ⟨path,calls,⟨source.src.arch,all,linkerContents l,copy,ordinary,id⟩,
    all property size,?_,written⟩
  rw [linkerContents]
  rfl

#print axioms consumes
#print axioms Consumes.reject
#print axioms Consumes.write
#print axioms Consumes.eliminate
#print axioms dispatch
#print axioms align
end DriverHeaderNotesBoth
