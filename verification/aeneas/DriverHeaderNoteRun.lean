import NoteBytes

/-! Evaluate the translated producer without a contract on add_property. -/
namespace DriverHeaderNote
open Aeneas Aeneas.Std Result bald_output_notes

structure Ordinary (l : NoteLayout) : Prop where
  arch : l.arch = .X86_64
  property : l.gnu_property = none
  attributes : l.riscv_attributes = none
  package : l.package = none
  memtag : l.memtag = none

variable {l : NoteLayout}

theorem Ordinary.room (h : Ordinary l) (own : List NoteBytes.Own)
    (id : ∀ v, l.build_id = some v → NoteBytes.Here l own v.section ∧ v.value.val < 2 ^ 31) :
    NoteBytes.Room l own := by
  refine ⟨h.arch,?_,id⟩
  intro _ _ m
  cases m <;> simp_all only [h.property,h.attributes,h.package,h.memtag,reduceCtorEq]

variable (σ : Type) [Foreign σ]

theorem last (h : Ordinary l) (own : Slice NoteBytes.Own) :
    notes (σ := σ) l own =
      (do let o ← build_id_note false ⟨l.outsecs,own⟩ l.build_id
          add (alloc.vec.Vec.new NoteBytes.Piece) o) := by
  rw [notes,h.property,h.attributes,h.package,h.memtag,h.arch]
  simp [properties_note,attributes,package_note,memtag_note,bald_elf_types.Arch.big_endian,
    core.option.Try.branch,core.option.FromResidual.from_residual,add,NoteBytes.Piece]

theorem empty (h : Ordinary l) (id : l.build_id = none) (own : Slice NoteBytes.Own) :
    notes (σ := σ) l own = ok (alloc.vec.Vec.new NoteBytes.Piece) := by
  rw [last σ h,id]
  simp [build_id_note,core.option.Try.branch,core.option.FromResidual.from_residual,add]

/-- A reachable, file-backed ID instead gives exactly its header. -/
theorem requested (h : Ordinary l) (own : Slice NoteBytes.Own) {v}
    (id : l.build_id = some v) (small : v.value.val < 2 ^ 31)
    (here : NoteBytes.Here l own.val v.section)
    (file : ∀ x, l.outsecs.val[NoteBytes.number v.section]? = some x → x.sh_type.val ≠ 8) :
    ∃ ps q, notes (σ := σ) l own = ok ps ∧ ps.val = [q] ∧
      q.2.val = NoteBytes.idHead v.value.val := by
  have room := h.room own.val (by
    intro u e
    cases id.symm.trans e
    exact ⟨here,small⟩)
  obtain ⟨o,run,head,present⟩ := NoteBytes.identity (own := own) room
  have yes := present v id file
  cases o with
  | none => contradiction
  | some q =>
    obtain ⟨u,e,_,bytes⟩ := head q rfl
    cases id.symm.trans e
    obtain ⟨ps,push,val⟩ := NoteBytes.add_run (alloc.vec.Vec.new _) (some q) (by simp; scalar_tac)
    rw [last σ h,run,bind_ok]
    exact ⟨ps,q,push,val,bytes⟩

#print axioms Ordinary.room
#print axioms empty
#print axioms requested
end DriverHeaderNote
