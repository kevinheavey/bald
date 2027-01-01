import SweptFilesExample
import SharedMarks
import GroupRing
import ClassFacts
import ReplayWitness

/-! With the marks of `SweptFilesExample`, section 1 of the first file, which is marked, refers to section 2, which is not. Sections 1 and 3 are a COMDAT group. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_state RunForward
open bald_input_types (InputSectionId ObjectFile)
open SweptFilesExample LiveMark GcExpand SharedMarks
namespace MarkExamples

def one : InputSectionId := ⟨0#u32,1#u32⟩
def two : InputSectionId := ⟨0#u32,2#u32⟩
/-- Its one edge leads from section 1 to section 2. -/
def graph : GcGraphView := ⟨slice [⟨slice [(2#u32 : Std.U32)],slice [0#u32,0#u32,1#u32,1#u32,1#u32],slice []⟩],slice [slice []],slice [vec []]⟩
def activation : Activation (σ := Unit) := ⟨⟨graph,files⟩,live⟩

theorem places_ : places live {one} = {1} := by simp [places,LiveMark.place,one]
theorem known (s) (h : s = one ∨ s = two) : Known live s :=
  ⟨valid s (by rcases h with rfl | rfl <;> simp [one,two]),.inl (by simp)⟩
theorem apart (t) (h : t = one ∨ t = two) : ∀ b ∈ ({one} : Set InputSectionId), LiveMark.place live b = LiveMark.place live t → b = t := by
  rintro b rfl same
  rcases h with rfl | rfl
  · rfl
  · simp [LiveMark.place,one,two] at same
theorem leads_ : leads graph one = [two] := by
  simp [leads,edgesOf,targetsOf,sibling,graph,one,two,GcExpand.goal,List.slice]
  rfl

/-- Section 1 is live, and section 2 isn't. -/
theorem lives : Activation.Insts.Bald_gc_unwindMarks.live activation one = ok true ∧ Activation.Insts.Bald_gc_unwindMarks.live activation two = ok false := by
  have views : Views live (places live {one}) (places live {one}) := by rw [places_]; exact views
  obtain ⟨b,run,yes⟩ := answers_live activation {one} one (known _ (.inl rfl)).valid (apart _ (.inl rfl)) views
  obtain ⟨c,run',no⟩ := answers_live activation {one} two (known _ (.inr rfl)).valid (apart _ (.inr rfl)) views
  refine ⟨run.trans (congrArg ok (yes.mpr rfl)),run'.trans (congrArg ok ?_)⟩
  cases c with
  | false => rfl
  | true => exact absurd (no.mp rfl) (by simp [one,two])

/-- Marking section 2 is new. -/
theorem marks_new : Activation.Insts.Bald_gc_unwindMarks.mark activation one two = ok (true,activation) := by
  have views : Views live (places live {one}) (places live {one}) := by rw [places_]; exact views
  obtain ⟨b,run,is⟩ := answers_mark activation {one} one two (known _ (.inr rfl)) (known _ (.inl rfl)) (apart _ (.inr rfl)) views
  rw [run,is.mpr (by simp [one,two])]

theorem ready : Ready graph live one := by
  refine ⟨?_,known _ (.inl rfl),fun t mem => by rw [leads_] at mem; exact known t (.inr (List.mem_singleton.mp mem))⟩
  constructor <;> simp [graph,one]

/-- Expanding section 1 lists section 2. -/
theorem expands : ∃ w, Activation.Insts.Bald_gc_unwindMarks.expand activation one (.new _) = ok (activation,w) ∧ two ∈ w.val := by
  have views : Views live (places live {one}) (places live {one}) := by rw [places_]; exact views
  obtain ⟨w,run,is⟩ := answers_expand activation {one} one ready (by simp [activation,graph,one,bald_gc_edges.GcFileEdges.borrows,core.slice.Slice.is_empty,slice]) (fun u mem b hb same => by
    rw [show activation.graph.stored = graph from rfl,leads_] at mem
    exact apart u (.inr (List.mem_singleton.mp mem)) b hb same) views (.new _) (by rw [show activation.graph.stored = graph from rfl,leads_]; simp; scalar_tac)
  exact ⟨w,run,(is two).mpr (.inr ⟨by rw [show activation.graph.stored = graph from rfl,leads_]; simp,by simp [one,two]⟩)⟩

/-- A batch of section 1 marks section 2. -/
theorem batched : ∃ w, expand_batch graph live (slice [one]) (.new _) = ok w := by
  obtain ⟨w,run,_⟩ := GcExpand.batch_exact graph live (slice [one]) (by simpa using ready) {1} {1} views (fun _ h => h) (.new _) (by simp; scalar_tac)
    (by simp [leads_]; scalar_tac)
  exact ⟨w,run⟩

/-- A global in section 2 is swept, since the section can go and has no mark. -/
theorem sweeps_two : sweeps live (slice [6#u64]) two = ok true := by
  obtain ⟨b,run,is⟩ := SweepFile.sweeps_exact live (slice [6#u64]) two {1} {1} views (fun _ => (known two (.inr rfl)).valid)
  rw [run,is.mpr ⟨by simp only [Slice.from_val]; decide,by simp [LiveMark.place,two]⟩]

/-! ### Groups and classes -/

def grouped : ObjectFile := { SweptFilesExample.first with comdat_groups := slice [⟨0#u64,slice [1#u32,3#u32],0#u32,0#u8,true⟩] }

/-- From section 1 the ring of its group leads to section 3. -/
theorem ringed : ∃ ring, group_ring grouped = ok ring ∧ GroupRingProofs.Rings [[1#u32,3#u32]] (alloc.vec.Vec.val ring) := by
  obtain ⟨ring,run,rings⟩ := GroupRingProofs.ring_exact grouped (by simp [grouped]) (by simp [grouped])
  exact ⟨ring,run,by simpa [grouped] using rings⟩
theorem visited : Relation.ReflTransGen (fun x y : bald_input_types.SectionId => [9#u32,3#u32,9#u32,1#u32][UScalar.val (ty := .U32) x]? = some y) (1#u32 : Std.U32) (3#u32 : Std.U32) :=
  GroupRingProofs.visits [1#u32,3#u32] [9#u32,9#u32,9#u32,9#u32] [9#u32,3#u32,9#u32,1#u32]
    ⟨rfl,fun i h => by simp at h; rcases i with _ | _ | i <;> first | rfl | omega,fun j apart => by
      rcases j with _ | _ | _ | _ | j <;> simp at apart ⊢⟩ _ _ (by simp) (by simp)

def text : Slice Std.U8 := slice [46#u8,116#u8]
/-- What GC reads from the class of a loaded section named `.t`. -/
theorem classed : ∃ c, ClassFacts.Noted (header 2#u64 0#u32) text c ∧ bald_section_class.SectionClass.gc_source c = ok true := by
  have h : ∃ c c', bald_section_class.SectionClass.of (header 2#u64 0#u32) = ok c ∧ bald_section_class.SectionClass.gc_candidate c (header 2#u64 0#u32) = ok true ∧
      bald_section_class.SectionClass.with_gc_name c text (header 2#u64 0#u32) = ok c' := by
    refine ⟨?_,?_,?_,?_,?_⟩
    rotate_left 2
    · set_option maxRecDepth 100000 in
      forward [header,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_MERGE,bald_elf_types.SHT_PROGBITS,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.SFRAME]
      rfl
    · set_option maxRecDepth 100000 in
      forward [header,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_MERGE,bald_elf_types.SHT_PROGBITS,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.SFRAME]
    · set_option maxRecDepth 100000 in
      forward [header,text,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_MERGE,bald_elf_types.SHT_PROGBITS,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.SFRAME]
      rfl
  obtain ⟨c,c',of_,asks,ran⟩ := h
  have noted : ClassFacts.Noted (header 2#u64 0#u32) text c' := .named of_ asks ran
  exact ⟨c',noted,by rw [(ClassFacts.noted_exact noted).1]; simp⟩

#print axioms lives
#print axioms marks_new
#print axioms expands
#print axioms batched
#print axioms sweeps_two
#print axioms ringed
#print axioms visited
#print axioms classed
end MarkExamples

namespace MarkExamples.BorrowedRows

def borrowed : ObjectFile := { SweptFilesExample.first with
  symbols := slice [ReplayWitness.symbol 0#u16,ReplayWitness.symbol 2#u16], first_global := 2#usize }

def view : MarkGraph (σ := Unit) :=
  ⟨⟨slice [⟨slice [],slice [0#u32,0#u32,0#u32,0#u32,0#u32],slice [2#u64]⟩],
    slice [slice []],slice [vec []]⟩,slice [borrowed]⟩

abbrev foreignBase : Calls Unit := inferInstance
local instance callsRows : Calls Unit := { foreignBase with
  function11 := fun _ _ => ok (.Full (slice [⟨0#u64,4294967297#u64,0#i64⟩,⟨4#u64,4294967298#u64,0#i64⟩])) }

/- With bit 1 set and no stored edges, the two rows name the same local at different offsets.
The live walk offers section 2 to its work list once. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem borrowed_marks : MarkGraph.expand view live one (.new _) = ok (vec [MarkExamples.two]) := by
  have bit : bald_gc_edges.GcFileEdges.borrows
      ⟨slice [],slice [0#u32,0#u32,0#u32,0#u32,0#u32],slice [2#u64]⟩ 1#usize = ok true := by
    obtain ⟨i,div,di⟩ := UScalar.div_spec 1#usize (y := 64#usize) (by decide)
    obtain ⟨j,md,dj⟩ := Straight.result (UScalar.rem_spec 1#usize (y := 64#usize) (by decide))
    have ih : i = 0#usize := UScalar.eq_of_val_eq (by simp [di])
    have jh : j = 1#usize := UScalar.eq_of_val_eq (by simp [dj])
    rw [ih] at div
    rw [jh] at md
    have ind : Slice.index_usize (slice [2#u64]) 0#usize = ok 2#u64 := by forward [slice]
    have sh : (1#u64 <<< 1#usize : Result Std.U64) = ok 2#u64 := by
      change UScalar.shiftLeft 1#u64 (1#usize : Std.Usize) = ok 2#u64
      simp [UScalar.shiftLeft,UScalarTy.numBits]
      rfl
    have wrap : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 1#usize) = 2#u64 := by
      have cast : UScalar.cast .U32 1#usize = 1#u32 := by
        apply UScalar.eq_of_val_eq
        simp
      rw [cast]
      rfl
    simp only [bald_gc_edges.GcFileEdges.borrows,core.slice.Slice.is_empty,bind_ok,div,md,ind]
    simp [*,slice,lift]
  have marked : Live.mark_from live MarkExamples.two one = ok true := by
    have kt := MarkExamples.known MarkExamples.two (.inr rfl)
    have ks := MarkExamples.known one (.inl rfl)
    obtain ⟨b,run,is⟩ := GcExpand.mark_from_wins live MarkExamples.two one kt.valid ks.valid kt.tracks ks.tracks _ _ views subset_rfl
    rw [run,is.mpr (by simp [LiveMark.place,MarkExamples.two])]
  simp only [live,one,MarkExamples.two,vec,alloc.vec.Vec.from] at marked
  forward [marked,bit,MarkGraph.expand,MarkGraph.expand_loop,MarkGraph.expand_loop.body,view,one,MarkExamples.two,
    live,SweptFilesExample.first,borrowed,slice,vec,header,ReplayWitness.symbol,
    callsRows,foreignBase,core.num.U32.MAX,U32.rMax,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX]

#print axioms borrowed_marks
end MarkExamples.BorrowedRows
