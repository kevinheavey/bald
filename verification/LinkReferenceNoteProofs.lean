import LinkReferenceNoteAudit
import LinkReferenceAttributes
import LinkReferencePackedProofs

/-! A selected ordinary note is a GC root. Its records cover the input
section exactly. Both the SHT_NOTE row and the PT_NOTE view are published
for the same packed output, even when several inputs share that row. -/
namespace LinkNote
open Relr.Elf Relr.Elf.Objects

inductive Records (b : ByteArray) (stop : Nat) : Nat → Prop
  | done : Records b stop stop
  | cons {p} : p+12 ≤ next b p → next b p ≤ stop → next b p % 4 = 0 →
      record b p stop → Records b stop (next b p) → Records b stop p

theorem records {b stop n p} (ok : complete b stop n p) : Records b stop p := by
  induction n generalizing p with
  | zero =>
    unfold complete at ok
    rw [eq_of_beq ok]
    exact .done
  | succ n ih =>
    simp only [complete,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with rfl | ⟨step,tail⟩
    · exact .done
    refine .cons ?_ ?_ ?_ step (ih tail)
    · unfold next desc align4
      omega
    · simp only [record,Bool.and_eq_true,decide_eq_true_eq] at step
      exact step.1.1.2
    · simp [next,align4]

/-- The entire write belongs to a single descriptor reached by
following records from the beginning of the input section. -/
inductive Within (b : ByteArray) (stop atPos width : Nat) : Nat → Prop
  | here {p} : record b p stop → desc b p ≤ atPos →
      atPos+width ≤ desc b p + number b (p+4) 4 → Within b stop atPos width p
  | later {p} : record b p stop → Within b stop atPos width (next b p) →
      Within b stop atPos width p

theorem within {b stop pos width n p} (ok : descriptor b stop pos width n p) :
    Within b stop pos width p := by
  induction n generalizing p with
  | zero => simp [descriptor] at ok
  | succ n ih =>
    simp only [descriptor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with ⟨h,⟨lo,hi⟩|later⟩
    · exact .here h lo hi
    · exact .later h (ih later)

end LinkNote

namespace LinkReference.Notes
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects Packing
set_option maxRecDepth 4096

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b out : ByteArray} {f : FileInfo}
  {s : Section} {inputs : List ByteArray} {slot : Slot}

theorem source (src : Origin inputs p idx b f s) (kind : s.kind = 7) :
    p.note ∧ LinkNote.Records b (s.start+s.size) s.start ∧
      ∀ pos ∈ activeRows b s (rowOffsets f s),
        ∃ k, kindOf (number b (pos+8) 4) = .ok k ∧
          LinkNote.Within b (s.start+s.size) (s.start+number b pos 8) k.form.width s.start := by
  refine ⟨by simp [(attributes src).note,kind],?_⟩
  obtain ⟨_,_,cs,q,read,rfl⟩ := src.2.2.2.2.2.2.2.1
  unfold readPart partFrom at read
  split at read
  · simp [pure,Except.pure] at read
  obtain ⟨name,_,next⟩ := bind_read read
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,types,_⟩ := bind_read next
  have allowed := (Bool.and_eq_true _ _).mp (checked types)
  have choice := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp allowed.1).1).1).1
  simp [kind,LinkArrays.valid,LinkArrays.isArray,
    show (ReadMode.reference == ReadMode.runtime) = false by rfl,
    show (ReadMode.reference == ReadMode.pic) = false by rfl,
    show (ReadMode.reference == ReadMode.picRuntime) = false by rfl] at choice
  refine ⟨LinkNote.records ((Bool.and_eq_true _ _).mp choice.1.2).2,?_⟩
  intro pos m
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp choice.2 pos m)
  cases k : kindOf (number b (pos+8) 4) with
  | error => simp [k,Except.toOption] at h
  | ok kind =>
    refine ⟨kind,rfl,LinkNote.within (n := s.size/12) ?_⟩
    simpa [k,Except.toOption] using h.2

theorem selected (ok : prepare r = .ok j) {ms} (archive : r.members = .ok ms)
    (file : (r.regular ++ ms)[idx]? = some b) (read : readInfoAs 8 1 b = .ok f)
    (selectedFile : some idx ∈ (select j.source.input).map Object.fileSlot)
    (sec : s ∈ f.sections.toList) (nonempty : 0 < s.size) (alloc : s.flags &&& 2 ≠ 0)
    (included : excluded s = false) (kind : s.kind = 7) (ordinary : specialNote b f s = false) :
    ∃ p, Origin (r.regular ++ ms) p idx b f s ∧ p.block ∈ j.source.blocks ∧
      (p ∈ j.parts ↔ p.block.object ∈ select j.source.input ∧ p.block.id ∉ discarded j.source.input ∧
        p.block.id ∉ j.source.excluded) :=
  retained_root ok archive file read selectedFile sec nonempty alloc included
    (by simp [retainedFlag,kind]) (.inr (.inr ordinary))

theorem published (ok : prepare r = .ok j) (image : Executable j out)
    (plain : j.options.script = none) (m : slot ∈ slots j)
    (src : Origin inputs slot.part idx b f s) (kind : s.kind = 7) :
    let i := slot.index + 1
    let h := OutputTables.allocatedHeader (linkedRow (outputs j) 0 slot.output)
    readHeader out (outputTables j).decoded i = .ok (h.name,h.sectionAt i,h.addr,h.alignment) ∧
      h.kind = 7 ∧ noteProgram slot.output ∈ loads out ∧ slot.output.region.program ∈ loads out := by
  intro i h
  have note := (source src kind).1
  obtain ⟨read,code,_⟩ := packed_section ok image m
  refine ⟨read,by simpa only [note,ite_true] using code,?_,(image_load image slot m).1⟩
  rw [programTable image]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  simp only [sectionNotes,plain,Option.isSome_none,Bool.false_eq_true,ite_false,notePrograms]
  exact List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_of_getElem? (slot_section m).1,(Group.note_eq (slot_member m)).trans note⟩)

end LinkReference.Notes
