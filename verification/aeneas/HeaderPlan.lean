import SectionPlan
import HeaderImage

/-! The names and the plan that Bald makes for the section headers give what
the writers and the reader of the headers need. -/
open Aeneas Aeneas.Std Result
namespace HeaderPlan
open HeaderStage HeaderImage SectionRows

/-- How Bald plans the end of a file of `n` bytes. `last` is where the symbol tables end. -/
structure Shaped (w : Work) (n : Nat) : Prop where
  arch : w.tail.arch = .X86_64
  valid : ∀ id ∈ w.tail.order.val, number id < w.tail.outsecs.val.length
  few : w.tail.order.val.length < 2 ^ 31
  sources : w.tail.emit_relocs.val.length + w.tail.link_order_targets.val.length ≤ Std.Usize.max
  short : SectionNames.room w.tail.outsecs.val w.tail.order.val + 48 < 2 ^ 32
  planned : ∃ (tables : Bool) (names : _) (last symbols symtab size : Std.U64), w.base.val ≤ last.val ∧ last.val + 4 * symbols.val < 2 ^ 62 ∧
    bald_output_section_headers.section_names w.tail.outsecs w.tail.order tables = ok names ∧
    bald_output_section_headers.SectionNames.headers names last symbols false = ok w.plan ∧
    bald_output_section_headers.SectionHeaderPlan.count w.plan (Slice.len w.tail.order) = ok w.shnum ∧
    bald_output_section_headers.SectionHeaderPlan.file_size w.plan w.tail.arch symtab (Slice.len w.tail.order) = ok size ∧ size.val = n
  shoff : w.shoff = w.plan.shoff
  /-- Sections with bytes in the file end there. -/
  ends : ∀ id ∈ w.tail.order.val, ∀ s, w.tail.outsecs.val[number id]? = some s →
    (s.sh_type.val ≠ 8 ∨ ∃ x ∈ w.tail.emit_relocs.val, number x.section = number id) → s.offset.val + s.size.val ≤ n

theorem gives {w : Work} {n} (h : Shaped w n) : Ends w n ∧ Wired w n := by
  obtain ⟨tables,names,last,symbols,symtab,size,le,room,run1,run2,run3,run4,rfl⟩ := h.planned
  obtain ⟨names',run,named⟩ := SectionNames.names w.tail.outsecs w.tail.order tables h.valid h.short
  obtain rfl := Result.ok_injective (run1.symm.trans run)
  have most := named.size
  have short := h.short
  have few := h.few
  obtain ⟨p,run,bare,placed⟩ := SectionPlan.planned names last symbols false (by omega)
  obtain rfl := Result.ok_injective (run2.symm.trans run)
  obtain ⟨le1,lt1,-⟩ := placed.rows bare
  have start : last.val ≤ w.plan.shstrtab_off.val ∧ w.plan.shstrtab_off.val < last.val + 4 * symbols.val + 4 := by
    cases e : w.plan.symtab_shndx with
    | none => rw [placed.adjacent e]; omega
    | some t => obtain ⟨a,b,-,c,d⟩ := placed.indices t e; omega
  have bytes : w.plan.shstrtab.val.length = names.bytes.val.length := by rw [placed.bytes]
  have len : (Slice.len w.tail.order).val = w.tail.order.val.length := by simp
  obtain ⟨size',run,total,many⟩ := SectionPlan.sized w.plan symtab (Slice.len w.tail.order) (by rw [len]; omega)
  rw [h.arch] at run4
  obtain rfl := Result.ok_injective (run4.symm.trans run)
  obtain ⟨c,run,count⟩ := many bare
  obtain rfl := Result.ok_injective (run3.symm.trans run)
  have rows : SectionPlan.extra w.plan = one w.plan.symtab_name + one w.plan.strtab_name + one w.plan.symtab_shndx + 2 := by
    have a := named.symtab.1
    have b := named.symtab.2.1
    unfold SectionPlan.extra one
    rw [placed.names.1,placed.names.2.1,a,b]
    cases tables <;> simp <;> omega
  rw [bare,len,rows] at total
  rw [len,rows] at count
  have total := total
  simp only [Bool.false_eq_true,ite_false] at total
  refine ⟨⟨h.arch,?_,h.valid,few,h.sources,by omega,le1,by omega⟩,⟨h.shoff,by omega,?_,?_,h.ends⟩⟩
  · rw [placed.offsets]; exact named.outputs.length_eq.symm
  · intro k id o i j
    rw [placed.offsets] at j
    rw [placed.bytes]
    obtain ⟨ki,rfl⟩ := List.getElem?_eq_some_iff.mp i
    obtain ⟨kj,rfl⟩ := List.getElem?_eq_some_iff.mp j
    exact (List.forall₂_iff_get.mp named.outputs).2 k ki kj
  · intro o e
    rw [placed.bytes]
    rw [placed.names.1,placed.names.2.1,placed.names.2.2.1,placed.names.2.2.2] at e
    exact named.tables o e

#print axioms gives
end HeaderPlan
