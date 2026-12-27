import DriverRefusalRowsIter
import DriverProductionCarryRows
import CrelWords

/-! Expose the parser callees behind the diagnostic extraction's foreign
types. Conversion preserves a full or compact table without reordering. -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open bald_reloc_records bald_elf_abi DriverDiagLive DriverDiagnosticRoom
open bald_input_parse.DriverProductionCarry (across entries)
variable {σ : Type} [Foreign σ] [Calls σ]

def project (x : bald_input_parse.bald_elf_abi.Rela) : Rela := ⟨x.r_offset,x.r_info,x.r_addend⟩
def native (x : Rela) : bald_input_parse.bald_elf_abi.Rela := ⟨x.r_offset,x.r_info,x.r_addend⟩

/-- A change of Rust type family at the ABI and section-class calls. -/
structure Access (σ : Type) [Foreign σ] [Calls σ] extends IteratorLaws σ where
  pack : bald_input_parse.bald_reloc_records.CompactRela → CompactRela (σ := σ)
  unpack : ∀ x, expand (pack x) = project (bald_input_parse.DriverProductionCarry.expand x)
  sym : ∀ x, Rela.sym (σ := σ) x = bald_input_parse.bald_elf_abi.Rela.sym (native x)
  alloc : bald_elf_types.SHF_ALLOC (σ := σ) = bald_input_parse.bald_elf_types.SHF_ALLOC
  exclude : bald_elf_types.SHF_EXCLUDE (σ := σ) = ok bald_input_parse.bald_elf_types.SHF_EXCLUDE
  classify : ∀ n lld, bald_section_class.is_eh_frame (σ := σ) n lld =
    bald_input_parse.bald_section_class.is_eh_frame n lld

variable (a : Access σ)

def convert : bald_input_parse.bald_reloc_records.Relocations → Relocations (σ := σ)
  | .Full s => .Full (across project s)
  | .Compact s => .Compact (across a.pack s)

theorem convert_rows (t : bald_input_parse.bald_reloc_records.Relocations) :
    contents a.toIteratorLaws (convert a t) = (entries t).map project := by
  cases t <;> simp [contents,convert,across,entries,List.map_map,Function.comp_def,a.unpack]

include a in
theorem extract (r : Rela) :
    Rela.sym (σ := σ) r = ok ⟨BitVec.ofNat 32 (r.r_info.val / 2^32)⟩ := by
  rw [a.sym]
  obtain ⟨v,run,val⟩ := bald_input_parse.sym_yields (r := native r)
  rw [run]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change v.val = (BitVec.ofNat 32 _).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  · exact val
  · have bound : r.r_info.val < 2^64 := r.r_info.hBounds
    omega

include a in
theorem classText : bald_section_class.is_eh_frame (σ := σ) textName false = ok false := by
  rw [a.classify]
  unfold bald_input_parse.bald_section_class.is_eh_frame
  rw [Stub.equal,bind_ok,decide_eq_false (by decide)]
  simp only [Bool.false_eq_true,ite_false,lift,bind_ok,core.slice.Slice.starts_with_u8]
  rfl

/-- An independent finite capacity check on physical table lengths.
Neither the counted diagnostic list nor the candidate masks occur here. -/
def Short (o : bald_input_types.ObjectFile (σ := σ)) : Prop :=
  ∀ i : Std.Usize, i.val < o.sections.val.length → ∀ t,
    bald_input_types.ObjectFile.relas_for o i = ok (.Ok t) →
    (match t with | .Full s => s.val.length | .Compact s => s.val.length) ≤ 2^28

private theorem perSection {o : bald_input_types.ObjectFile (σ := σ)} (h : Short o)
    (n : Nat) (lt : n < o.sections.val.length) : (rows a.toIteratorLaws o n).length ≤ 2^28 := by
  unfold rows
  split
  · rename_i fit
    let i := Std.Usize.ofNatCore n fit
    have bound : i.val < o.sections.val.length := by simpa [i] using lt
    cases call : bald_input_types.ObjectFile.relas_for o i with
    | ret r =>
      cases r with
      | Ok t =>
        have len := h i bound t call
        cases t <;> simpa [contents] using len
      | Err e => simp
    | vis eff k => simp
    | div => simp
  · simp

theorem room {o : bald_input_types.ObjectFile (σ := σ)} (h : Short o)
    (few : o.sections.val.length ≤ 8) : fileCount (rows a.toIteratorLaws) o < 2^32 := by
  have count (l : List Nat) (inside : ∀ n ∈ l, n < o.sections.val.length) :
      (l.flatMap (rows a.toIteratorLaws o)).length ≤ l.length * 2^28 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.forall_mem_cons] at inside
      have := perSection a h i inside.1
      have := ih inside.2
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
      omega
  have total := count (List.range' 0 o.sections.val.length) (by simp)
  rw [List.length_range'] at total
  unfold fileCount records
  omega

#print axioms convert_rows
#print axioms extract
#print axioms classText
#print axioms room
end LinkReference.Equivalence.DriverRefusalRows
