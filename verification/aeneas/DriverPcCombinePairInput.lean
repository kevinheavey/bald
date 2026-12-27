import DriverGnuDomainExamples

/-! Raw exclusions for the driver pair. Inspect every section, not just
the six retained contributions. The ELF64 symbol test includes local
symbols and unused definitions. These are input checks. The Rust
classifier and the propagation of Resolution.has_common are separate. -/
open LinkReference.Equivalence
open DriverPositiveExample
open Relr.Elf (number)
namespace DriverPcCombine

/-- Section numbers having the SHF_MERGE bit, before any further tests. -/
def flagged (b : ByteArray) : List Nat :=
  (List.range (number b 60 2)).filter fun i =>
    number b (number b 40 8 + 64*i + 8) 8 &&& 16 != 0

/-- An ELF64 SHT_SYMTAB record with SHN_COMMON in st_shndx. -/
def hasCommonAt (b : ByteArray) (p : Nat) : Bool :=
  number b (p+4) 4 == 2 &&
    (List.range (number b (p+32) 8 / 24)).any fun j =>
      number b (number b (p+24) 8 + 24*j + 6) 2 == 0xfff2

def anyCommon (b : ByteArray) : Bool :=
  (List.range (number b 60 2)).any fun i => hasCommonAt b (number b 40 8 + 64*i)

private theorem bare {b names length p} (h : DriverGnuDomain.smallSection b names length p = true) :
    (number b (p+8) 8 &&& 16) = 0 ∧ hasCommonAt b p = false := by
  simp only [DriverGnuDomain.smallSection, Bool.and_eq_true] at h
  obtain ⟨_,kind⟩ := h
  constructor
  · split at kind
    · rw [eq_of_beq (Bool.and_eq_true_iff.mp kind).1]; decide
    · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at kind
      rcases kind with ((⟨a,_⟩|⟨a,_⟩)|⟨a,_⟩) <;> rw [a] <;> decide
    · rw [eq_of_beq (Bool.and_eq_true_iff.mp kind).1]; decide
    · rw [eq_of_beq (Bool.and_eq_true_iff.mp kind).1]; decide
    · simp only [Bool.and_eq_true,beq_iff_eq] at kind
      rw [kind.1.1.1.1.1.2]; decide
    · simp only [Bool.and_eq_true,beq_iff_eq] at kind
      rw [kind.1.1.1.1.1]; decide
    · cases kind
  · by_cases sym : number b (p+4) 4 = 2
    · rw [sym] at kind
      simp only [Bool.and_eq_true] at kind
      simp only [hasCommonAt,sym,beq_self_eq_true,Bool.true_and,List.any_eq_false,beq_iff_eq]
      intro j hj
      have record := List.all_eq_true.mp kind.2 j hj
      simp only [Bool.and_eq_true,decide_eq_true_eq] at record
      exact Nat.ne_of_lt (Nat.lt_trans record.1.2 (by decide))
    · simp [hasCommonAt,sym]

theorem no_candidates {b} (h : DriverGnuDomain.regular b = true) :
    flagged b = [] ∧ anyCommon b = false := by
  simp only [DriverGnuDomain.regular,Bool.and_eq_true] at h
  have each := List.all_eq_true.mp h.2
  constructor
  · exact List.filter_eq_nil_iff.mpr fun i hi => by simp [(bare (each i hi)).1]
  · exact List.any_eq_false.mpr fun i hi => Bool.eq_false_iff.mp (bare (each i hi)).2

def pcMerge := (flagged PC.first).map (0,·) ++ (flagged LinkShared.second).map (1,·)

def pcCommon := anyCommon PC.first || anyCommon LinkShared.second

theorem pc_inputs : pcMerge = [] ∧ pcCommon = false := by
  obtain ⟨a,b⟩ := no_candidates DriverGnuDomain.caller
  obtain ⟨c,d⟩ := no_candidates DriverGnuDomain.callee
  simp [pcMerge,pcCommon,a,b,c,d]

/-- Set SHF_MERGE on the first object's .text, or change _start's
st_shndx to SHN_COMMON. Leave every other byte alone. -/
private def merged := PC.first.set! (248+64+8) 22
private def commonStart := (PC.first.set! (80+24+6) 0xf2).set! (80+24+7) 0xff

set_option maxRecDepth 100000 in
theorem raw_rejects :
    flagged merged = [1] ∧ anyCommon commonStart = true ∧
    DriverGnuDomain.regular merged ≠ true ∧ DriverGnuDomain.regular commonStart ≠ true := by
  have a : flagged merged = [1] := by decide +kernel
  have b : anyCommon commonStart = true := by decide +kernel
  exact ⟨a,b,fun h => List.cons_ne_nil _ _ (a.symm.trans (no_candidates h).1),
    fun h => Bool.false_ne_true ((no_candidates h).2.symm.trans b)⟩

#print axioms no_candidates
#print axioms pc_inputs
#print axioms raw_rejects
end DriverPcCombine
