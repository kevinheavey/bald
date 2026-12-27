import SectionPlan
import AlignUp
import LayoutSegments
import DriverWriterSeparation

/-! The ordinary ELF64 directory, without a symbol section-index table.
The driver supplies the serialized lengths. The translated callees determine
the name and section-header offsets and the file size. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionApart
open DriverWriters DriverWriters.Separation bald_output_section_headers

/-- When symbol tables are present, the section count decides whether the
four pieces of Tail suffice. -/
theorem indexTable (outs : Slice SectionNames.Section) (order : Slice SectionNames.Id)
    (valid : ∀ id ∈ order.val, UScalar.val (ty := .U32) id < outs.val.length)
    (room : SectionNames.room outs.val order.val + 48 < 2 ^ 32) :
    ∃ n, section_names outs order true = ok n ∧
      (n.symtab_shndx = none ↔ order.val.length < 0xff00) := by
  obtain ⟨n,run,info⟩ := SectionNames.names outs order true valid room
  refine ⟨n,run,?_⟩
  have test := info.symtab.2.2
  cases h : n.symtab_shndx <;> simp [h] at test ⊢ <;> omega

/-- The successful calls used by the ordinary output driver. The arithmetic
bounds here are those of SectionPlan.planned and SectionPlan.sized. -/
structure DirectoryRun (t : Tail) (n : bald_output_section_headers.SectionNames)
    (split last symbols : Std.U64) (outputs : Std.Usize) (p : SectionHeaderPlan)
    (count total : Std.U64) : Prop where
  endStrings : last.val = split.val + t.symbols.size + t.strings.size
  ordinary : n.symtab_shndx = none
  names : t.names.size = n.bytes.val.length
  headers : SectionNames.headers n last symbols false = ok p
  rows : SectionHeaderPlan.count p outputs = ok count
  sections : t.sections.size = 64 * count.val
  size : SectionHeaderPlan.file_size p .X86_64 split outputs = ok total
  space : last.val + 4 * symbols.val + n.bytes.val.length + 12 ≤ 2 ^ 64
  fit : p.shoff.val + 64 * (outputs.val + 5) < 2 ^ 64

/-- Match the offsets of the serialized pieces against the actual plan,
including the alignment gap after the names. -/
theorem DirectoryRun.offsets {t n split last symbols outputs p count total}
    (run : DirectoryRun t n split last symbols outputs p count total) (align : split.val % 8 = 0) :
    p.shstrtab_off.val = split.val + t.symbols.size + t.strings.size ∧
    p.shoff.val = split.val + t.shoff ∧ total.val = p.shoff.val + t.sections.size := by
  obtain ⟨p',hp,bare,placed⟩ := SectionPlan.planned n last symbols false run.space
  have eq : p' = p := by simpa using hp.symm.trans run.headers
  subst p'
  have noIndex : p.symtab_shndx = none := by
    have h := placed.names.2.2.1.trans run.ordinary
    simpa using h
  have start := placed.adjacent noIndex
  have gap := placed.rows bare
  rw [start,placed.bytes,← run.names,run.endStrings] at gap
  obtain ⟨z,hz,sz,rows⟩ := SectionPlan.sized p split outputs run.fit
  have eq : z = total := by simpa using hz.symm.trans run.size
  subst z
  obtain ⟨c,hc,vc⟩ := rows bare
  have eq : c = count := by simpa using hc.symm.trans run.rows
  subst c
  refine ⟨start.trans run.endStrings,?_,?_⟩
  · unfold Tail.shoff
    omega
  · rw [run.sections,vc]
    simpa [bare] using sz

/-- The driver imports bald_arithmetic::align_up_pow2 as align_up. The
layout-segments translation includes this same callee. Its addition wraps
even with overflow checks enabled. -/
theorem split (end_ : Std.U64) (room : end_.val + 7 < 2^64) :
    ∃ y, bald_layout_segments.bald_arithmetic.align_up_pow2 end_ 8#u64 = ok y ∧
      y.val = (end_.val + 7) / 8 * 8 := by
  let sum := core.num.U64.wrapping_add end_ 7#u64
  have eq : sum.val = end_.val + 7 := by
    simp [sum,core.num.U64.wrapping_add_val_eq,Std.U64.size,Std.U64.numBits]
    exact room
  refine ⟨sum &&& ~~~7#u64,?_,?_⟩
  · unfold bald_layout_segments.bald_arithmetic.align_up_pow2
    have check : core.num.U64.is_power_of_two 8#u64 = ok true := by
      simp [core.num.U64.is_power_of_two,UScalar.is_power_of_two,show Nat.isPowerOfTwo 8 from ⟨3,rfl⟩]
    have pass : massert True = ok () := rfl
    have sub : (8#u64 - 1#u64 : Result Std.U64) = ok 7#u64 := rfl
    have wrap : Std.U64.wrapping_sub 8#u64 1#u64 = 7#u64 := rfl
    simp only [*,lift,bind_ok,sum]
  exact AlignUp.masked (a := 8#u64) (x := end_) (m := 7#u64) (y := sum) ⟨3,by decide,rfl⟩ rfl eq

/-- Keep only the two cut points needed at a reached writer call. -/
def Directory (t : Tail) (base size : Nat) : Prop :=
  ∃ n split last symbols outputs p count total,
    DirectoryRun t n split last symbols outputs p count total ∧ base = split.val ∧ size = total.val

namespace Directory
variable {t : Tail} {base size : Nat}

theorem ofCalls {n split_ last symbols outputs p count total}
    (run : DirectoryRun t n split_ last symbols outputs p count total)
    (end_ : Std.U64) (room : end_.val + 7 < 2^64)
    (call : bald_layout_segments.bald_arithmetic.align_up_pow2 end_ 8#u64 = ok split_) :
    Directory t ((end_.val + 7) / 8 * 8) total.val := by
  obtain ⟨v,h,e⟩ := split end_ room
  obtain rfl : v = split_ := by simpa using h.symm.trans call
  exact ⟨_,_,_,_,_,_,_,_,run,e.symm,rfl⟩

theorem small (h : Directory t base size) : size < 2 ^ 64 := by
  obtain ⟨_,_,_,_,_,_,_,total,_,_,rfl⟩ := h
  exact total.bv.isLt

theorem size_eq {u : Nat} (h : Directory t base size) (align : base % 8 = 0) :
    size = base + (t.extra u).tail := by
  obtain ⟨_,_,_,_,_,_,_,_,run,rfl,rfl⟩ := h
  obtain ⟨_,off,sz⟩ := run.offsets align
  simp only [sz,off,Tail.extra,Nat.add_assoc]

theorem inside (h : Directory t base size) (align : base % 8 = 0) :
    Plan.Inside base size (t.pieces base) :=
  t.inside (h.size_eq (u := 0) align)

/-- Cutting even one byte off the returned size loses the end of the
section-header piece. -/
theorem short (h : Directory t base size) (align : base % 8 = 0) {m : Nat} (lt : m < size) :
    ¬Plan.Inside base m (t.pieces base) := by
  intro fits
  have last := (fits (base + t.shoff,t.sections) (by simp [Tail.pieces])).2
  change base + t.shoff + t.sections.size ≤ m at last
  rw [h.size_eq (u := 0) align] at lt
  simp only [Tail.extra] at lt
  omega

end Directory

#print axioms split
#print axioms Directory.ofCalls
#print axioms indexTable
#print axioms DirectoryRun.offsets
#print axioms Directory.small
#print axioms Directory.size_eq
#print axioms Directory.inside
#print axioms Directory.short
end DriverProductionApart
