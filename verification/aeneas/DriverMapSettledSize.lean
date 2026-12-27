import SectionPlan

/-! The regular x86-64 header path in write_inner. Use the existing ELF
catalog entry output-section-headers, with SectionPlan from each mode.
The budget is on the inputs to headers, before file_size is computed.
There is no input for the desired file length. -/
namespace DriverMapSettled
open Aeneas Aeneas.Std bald_output_section_headers

structure Tables where
  names : bald_output_section_headers.SectionNames
  sym : Std.U64
  last : Std.U64
  symbols : Std.U64
  outputs : Std.Usize

def Regular (t : Tables) : Prop :=
  t.sym.val ≤ t.last.val ∧
  t.last.val + 4 * t.symbols.val + t.names.bytes.val.length + 12 +
    64 * (t.outputs.val + 5) ≤ 65536

def fileSize (t : Tables) : Result Std.U64 := do
  let p ← SectionNames.headers t.names t.last t.symbols false
  SectionHeaderPlan.file_size p .X86_64 t.sym t.outputs

theorem smallSize (t : Tables) (reg : Regular t) :
    ∃ n, fileSize t = .ok n ∧ 0 < n.val ∧ n.val < 65536 ∧ t.sym.val ≤ n.val ∧
      ∃ p, SectionNames.headers t.names t.last t.symbols false = .ok p ∧
        SectionHeaderPlan.file_size p .X86_64 t.sym t.outputs = .ok n ∧
        n.val = p.shoff.val + 64 * (t.outputs.val + SectionPlan.extra p) := by
  obtain ⟨first, budget⟩ := reg
  obtain ⟨p, built, headers, placed⟩ :=
    SectionPlan.planned t.names t.last t.symbols false (by omega)
  obtain ⟨lo, hi, _⟩ := placed.rows headers
  have bytes := congrArg List.length placed.bytes
  have names : t.last.val ≤ p.shstrtab_off.val ∧
      p.shstrtab_off.val < t.last.val + 4 * t.symbols.val + 4 := by
    cases ix : p.symtab_shndx with
    | none => rw [placed.adjacent ix]; omega
    | some x => obtain ⟨_, _, _, _, _⟩ := placed.indices x ix; omega
  obtain ⟨n, size, exactSize, _⟩ :=
    SectionPlan.sized p t.sym t.outputs (by omega)
  rw [headers, ite_eq_right (by decide)] at exactSize
  have extra : 2 ≤ SectionPlan.extra p ∧ SectionPlan.extra p ≤ 5 := by
    unfold SectionPlan.extra SectionRows.one
    split <;> split <;> decide
  refine ⟨n, ?_, by omega, by omega, by omega, p, built, size, exactSize⟩
  unfold fileSize
  simp only [built, bind_ok]
  exact size

#print axioms smallSize
end DriverMapSettled
