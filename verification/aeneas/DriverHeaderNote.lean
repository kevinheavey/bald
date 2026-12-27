import DriverHeaderNoteLayout
import DriverDeliveredHeadersProducer

/-! The note boundary of DriverDeliveredHeaders.delivered. -/
namespace DriverHeaderNote
open LinkReference LinkReference.Equivalence DriverGnuDomain BaldStage
open Aeneas Aeneas.Std Result HeaderStage DriverDeliveredHeaders LinkRoutes DriverWriters

variable {μ δ : Type} [bald_output_apply_types.Foreign μ] [bald_output_header_layout.Foreign δ]
  {p : BaldStage.Program μ} {s : BaldStage.Sections} {a : Layout (δ := δ)} {w : Work}

/-- The known field of HeaderClaims.Ready, independently of note allocation. -/
theorem known (reads : DirectReads p) (placed : Physical p s)
    (off : p.settings.finish.buildId = none) : HeaderNote.Known p.settings s w := by
  constructor
  · intro _ _ _ hit
    exact Nat.lt_trans (small reads placed hit) (by decide)
  · intro _ on
    rw [off] at on
    contradiction

theorem fromArguments {disk args xs} (domain : Domain disk args)
    (cmd : Arguments disk args p.settings xs) (reads : DirectReads p) (ix : Indexed p s a) :
    HeaderNote.Known p.settings s w :=
  known reads (physical ix) (settings domain cmd).1

variable (σ : Type) [bald_output_notes.Foreign σ]

/-- The GNU handoff supplies both the off switch and the note facts. Every
initial byte, including any nonzero bytes, survives this step. -/
theorem delivered {disk args j} (domain : Domain disk args) (hands : HandsFor .gnu disk args j)
    (same : SameOptions p.settings j) (reads : DirectReads p) (ix : Indexed p s a)
    (src : Sources args p a) (copy : Copy a w.notes) (old : Slice U8) (addr : Addresses) :
    p.settings.finish.buildId = none ∧ HeaderNote.Known p.settings s w ∧
    Ordinary w.notes ∧ w.notes.build_id = none ∧ NoteBytes.Room w.notes w.own.val ∧
    Note w addr (bytesOf old) ∧ HeaderClaims.Filled w addr (bytesOf old) (bytesOf old) ∧
    ∃ ps, bald_output_notes.notes (σ := σ) w.notes w.own = ok ps ∧
      ps.val = [] ∧ ps.val.foldl lay old.val = old.val ∧ noteStores ps.val = [] ∧
      write (bytesOf old) (noteStores ps.val) = bytesOf old := by
  have opts := handed domain hands same
  obtain ⟨h,id⟩ := fields domain reads opts src copy
  refine ⟨opts.1,known reads (physical ix) opts.1,h,id,h.room _ ?_,?_,.inl ⟨id,rfl⟩,
    _,empty σ h id w.own,rfl,rfl,rfl,rfl⟩
  all_goals intro _ on; rw [id] at on; contradiction

/-- Eliminate the note call and intermediate buffer from the real producer
relation in both directions. All remaining calls are on the original image
or their respective predecessors. -/
theorem projected {τ : Type} [bald_output_section_headers.Foreign τ]
    {par : Par} {old : Slice U8} {sym ns ts hs : Stores}
    (h : Ordinary w.notes) (id : w.notes.build_id = none) :
    Projected σ τ par w old sym ns ts hs ↔ ns = [] ∧
    ∃ mid filled symbols last : Slice U8,
      bald_output_program_headers.write_elf_headers par old w.layout w.shoff w.shnum = ok (.Ok (),mid) ∧
      bytesOf filled = write (bytesOf mid) sym ∧
      symbols.val = filled.val.drop w.base.val ∧
      bald_output_section_headers.write (σ := τ) symbols w.base w.tail w.plan w.tables = ok (.Ok (),last) ∧
      ts = sym ++ emit w.plan.shstrtab_off.val (octets (last.val.drop (w.plan.shstrtab_off.val - w.base.val))) ∧
      hs = emit 0 (octets (mid.val.take (64 + 56 * w.layout.phnum.val))) := by
  have run := empty σ h id w.own
  constructor
  · rintro ⟨ps,noted,mid,f,u,v,call,laid,front,fill,cut,back,n,t,b⟩
    obtain rfl : ps = alloc.vec.Vec.new NoteBytes.Piece := by simpa using call.symm.trans run
    have eq : noted = old := Slice.ext _ _ laid
    subst noted
    exact ⟨n,mid,f,u,v,front,fill,cut,back,t,b⟩
  · rintro ⟨rfl,mid,f,u,v,front,fill,cut,back,t,b⟩
    exact ⟨_,old,mid,f,u,v,run,rfl,front,fill,cut,back,rfl,t,b⟩

#print axioms known
#print axioms fromArguments
#print axioms delivered
#print axioms projected
end DriverHeaderNote
