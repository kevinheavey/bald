import SectionStops
import SectionThreads
import ApplyTlsRefuse

/-! The records that stop the link: ordinary fields whose value doesn't fit, and whatever `apply` refuses. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v a : Std.I64} {l : L} {i : Std.Usize}

/-- **`apply` refuses the record**, which isn't one with a shorter way. -/
theorem apply_stops {part : Nat × Nat} (at_ : bald_reloc_records.Relocations.at relas i = ok r) (p : Apply.Goes M look l S r t n k v a)
    (code : t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32) (narrow : t ≠ bald_elf_types.R_X86_64_32) (inside : k.val ≤ old.length)
    (bad : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same part s.val old → Apply.Refused (apply false s (Apply.input S r t n k v a))) : Stops M D false look S relas old l i part := by
  intro s big size same
  obtain ⟨e,u,run⟩ := bad s big size same
  exact ⟨r,e,l,false,u,at_,direct_no p.toRecord code.1 narrow,p.row D false false s u _ (by omega) (Apply.store_applied M false p.toRecord code run)⟩

/-- **The value of a field doesn't fit.** -/
theorem field_stops {x : Apply.Known} (at_ : bald_reloc_records.Relocations.at relas i = ok x.rela) (same : S.values.val.length = S.symbol_flags.val.length) (speaks : Apply.Speaks σ) (known : SystemLink.X86.rule x.type.val = some x.rule)
    (goes : Apply.Goes M look l S x.rela x.type x.symbol x.offset x.value x.addend) (checked : Apply.Checked S x) {part : Nat × Nat}
    (finds : ∀ s : Slice Std.U8, s.val.length = old.length → Same part s.val old → Apply.Finds s (Apply.input S x.rela x.type x.symbol x.offset x.value x.addend) x.meaning x.type.val)
    (place : Apply.At (Apply.input S x.rela x.type x.symbol x.offset x.value x.addend).place x.address) (over : x.rule.holds x.field.value = false) (room : x.offset.val+x.rule.width ≤ old.length) :
    Stops M D false look S relas old l i part := by
  intro s big size fresh
  have finds := finds s size fresh
  obtain ⟨e,u,put⟩ := Apply.store_refused M speaks goes.toRecord x.meaning x.address checked.code known finds place checked.strict over big (by omega)
  refine ⟨x.rela,e,l,false,u,at_,?_,goes.row D false false s u _ (by omega) put⟩
  by_cases word : x.type = bald_elf_types.R_X86_64_64 ∨ x.type = bald_elf_types.R_X86_64_32
  · rcases Apply.direct_field (s := s) goes.toRecord same (goes.direct word) goes.addend with h | ⟨u,_,direct⟩
    · exact h
    · have fit := (direct.agrees x.meaning x.address 0 known finds (by exact Nat.two_pow_pos _)).2
      have valid : x.rule.holds x.field.value = true := fit
      exact absurd valid (by simp [over])
  · exact direct_no goes.toRecord (fun h => word (.inl h)) fun h => word (.inr h)

#print axioms apply_stops
#print axioms field_stops
end Steps
