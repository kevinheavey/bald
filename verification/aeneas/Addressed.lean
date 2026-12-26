import LayoutSectionOverlap
import Straight

/-! **Sections keep their addresses.** After the address stage the driver calls `make_room` and `check_sections` with the sections and segments. They may change
them for `--execute-only`, for an incremental link and in 32-bit images, but not in an ordinary x86-64 link. `header_table`
then settles the number of program headers. -/
open Aeneas Aeneas.Std Result bald_layout_section_overlap
set_option linter.unusedSimpArgs false
namespace Addressed
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Without those options `make_room` changes nothing, and the file ends where it did. -/
theorem room_kept (segments : Slice bald_layout_placement.Segment) (outsecs : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (order : Slice bald_layout_merge_types.OutputSectionId) (finish : Std.U64) :
    make_room none (false,false) segments outsecs order finish = ok (finish,segments,outsecs) := by
  simp [make_room]

/-- Whatever `check_sections` finds, it leaves the sections of an x86-64 image as they are. -/
theorem check_kept (diagnostics) (outsecs outsecs' : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (order : Slice bald_layout_merge_types.OutputSectionId) (check : Bool) (kind : Bool × Bool × Bool) (script) (r)
    (run : check_sections diagnostics outsecs order (check,.X86_64) kind script = ok (r,outsecs')) : outsecs' = outsecs := by
  have got {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : m >>= f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
    cases m <;> simp_all
  have same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h
  have wide : bald_elf_types.Arch.is_32bit .X86_64 = ok false := by simp [bald_elf_types.Arch.is_32bit]
  obtain ⟨b,is,run⟩ := got run
  obtain rfl : false = b := same (wide.symm.trans is)
  obtain ⟨x,-,run⟩ := got run
  obtain ⟨c,-,run⟩ := got run
  rcases c with c | c
  · by_cases on : check = true
    · subst on
      obtain ⟨y,-,run⟩ := got run
      rcases y with y | y
      · exact (congrArg Prod.snd (same run)).symm
      · obtain ⟨z,-,run⟩ := got run
        exact (congrArg Prod.snd (same run)).symm
    · obtain rfl : check = false := by simpa using on
      exact (congrArg Prod.snd (same run)).symm
  · obtain ⟨z,-,run⟩ := got run
    exact (congrArg Prod.snd (same run)).symm

omit [Foreign σ] [Calls σ] in
private theorem saturates (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) : (core.num.U64.saturating_add x y).val = x.val + y.val := by
  change (BitVec.ofNat 64 (Min.min (UScalar.max .U64) (x.val + y.val))).toNat = _
  have : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max,U64.max_eq]
  rw [BitVec.toNat_ofNat,this,Nat.min_eq_right (by omega),Nat.mod_eq_of_lt h]

/-- The segment holds the program headers, which begin after `header` bytes and end at `finish`. -/
def Maps (header finish : Std.U64) (s : bald_layout_placement.Segment) : Prop :=
  s.offset.val ≤ header.val ∧ finish.val ≤ s.offset.val + s.filesz.val

omit [Foreign σ] [Calls σ] in
/-- **The number of program headers.** A PT_PHDR that is not required stays exactly if a segment maps the headers. If it goes, there is one header fewer. -/
theorem table_mapped (segments : Slice bald_layout_placement.Segment) (header finish : Std.U64) (phdr required : Bool) (phnum : Std.U64)
    (some_ : phdr = true → 1 ≤ phnum.val) (fits : ∀ s ∈ segments.val, s.offset.val + s.filesz.val < 2 ^ 64) :
    ∃ b n, header_table segments (header,finish) (phdr,required) phnum = ok (b,n) ∧ n.val = phnum.val - (if phdr = b then 0 else 1) ∧
      (b = true ↔ phdr = true ∧ (required = true ∨ ∃ s ∈ segments.val, Maps header finish s)) := by
  cases phdr with
  | false => exact ⟨false,phnum,by simp [header_table],by simp,by simp⟩
  | true =>
  cases required with
  | true => exact ⟨true,phnum,by simp [header_table],by simp,by simp⟩
  | false =>
    let hit (s : bald_layout_placement.Segment) : Bool := decide (s.offset ≤ header) && decide (finish ≤ core.num.U64.saturating_add s.offset s.filesz)
    have agrees (s : bald_layout_placement.Segment) :
        bald_layout_placement.header_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SegmentBool.call_mut (header,finish) s =
          ok (hit s,(header,finish)) := by
      unfold bald_layout_placement.header_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SegmentBool.call_mut
      by_cases a : s.offset.val ≤ header.val <;> simp [a,lift,hit] <;> rfl
    have found := core.slice.iter.IteratorSliceIter.find_eq
      bald_layout_placement.header_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SegmentBool (header,finish) hit agrees segments 0 _ rfl
    rw [show segments.val.drop 0 = segments.val from rfl] at found
    change core.slice.iter.IteratorSliceIter.find _ _ _ = _ at found
    have run : bald_layout_placement.header_segment segments header finish = ok (segments.val.find? hit) := by
      unfold bald_layout_placement.header_segment core.slice.Slice.iter
      simp only [bind_ok]
      erw [found]
      simp only [bind_ok,uncurry_apply_pair]
    have means (s) (mem : s ∈ segments.val) : hit s = true ↔ Maps header finish s := by
      simp only [hit,Bool.and_eq_true,decide_eq_true_eq,Maps]
      rw [← saturates s.offset s.filesz (fits s mem)]
      rfl
    cases e : segments.val.find? hit with
    | some s =>
      have mem := List.mem_of_find?_eq_some e
      exact ⟨true,phnum,by simp [header_table,run,e],by simp,by simp; exact ⟨s,mem,(means s mem).mp (List.find?_some e)⟩⟩
    | none =>
      obtain ⟨n,n1,n1',n2⟩ := Straight.minus64 phnum 1#u64 (some_ rfl)
      refine ⟨false,n,by simp [header_table,run,e,n1,n1',lift],by simpa using n2,?_⟩
      have no := List.find?_eq_none.mp e
      simp only [Bool.false_eq_true,true_and,false_or,false_iff]
      rintro ⟨s,mem,m⟩
      exact no s mem ((means s mem).mpr m)

omit [Foreign σ] [Calls σ] in
/-- **A link in GNU mode that has a loader keeps its PT_PHDR.** The rule asks for one, and a required one stays. -/
theorem loader_kept (magic : bald_args_elf.Magic) (headerless : Bool) (segments : Slice bald_layout_placement.Segment) (ends : Std.U64 × Std.U64) (phnum : Std.U64) :
    bald_layout_segments.headers.has_phdr_header true false magic headerless = ok true ∧ header_table segments ends (true,true) phnum = ok (true,phnum) := by
  obtain ⟨header,finish⟩ := ends
  constructor
  · simp [bald_layout_segments.headers.has_phdr_header,bald_layout_segments.headers.has_interp_header]
  · simp [header_table]

#print axioms table_mapped
#print axioms loader_kept
#print axioms room_kept
#print axioms check_kept
end Addressed
