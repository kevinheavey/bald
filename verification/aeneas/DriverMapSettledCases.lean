import DriverMapSettledResult

namespace DriverMapSettled.Cases
open Aeneas Aeneas.Std LinkRoutes

/-- One section .t ends at 0x100d, then the aligned null symbol, a
one-byte string table, names and five rows. -/
def exampleFile : Source where
  names := {
    bytes := .from [0#u8,46#u8,116#u8,0#u8,
      46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,
      46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8,
      46#u8,115#u8,104#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8] (by simp; scalar_tac)
    offsets := .from [1#u32] (by simp; scalar_tac)
    symtab := some 4#u32, strtab := some 12#u32, shstrtab := 20#u32, symtab_shndx := none }
  outputs := 1#usize
  dataEnd := 4109
  symBytes := 24
  strBytes := 1
  sectionBytes := 5

theorem budget : Fits exampleFile := by
  change 5 < 2^64 ∧ 4137 + 4 * 1 + 30 + 12 + 64 * (1 + 5) ≤ 65536
  decide

theorem computed {n} (size : fileSize (tables exampleFile budget) = .ok n) :
    n.val = 4488 := by
  let t := tables exampleFile budget
  obtain ⟨m, done, _, _, _, p, built, _, exactSize⟩ := smallSize t (regular _ budget)
  have eq : n = m := Result.ok_injective (size.symm.trans done)
  obtain ⟨q, made, bare, placed⟩ :=
    SectionPlan.planned t.names t.last t.symbols false
      (by change 4137 + 4 * 1 + 30 + 12 ≤ 2^64; decide)
  have plans : p = q := Result.ok_injective (built.symm.trans made)
  subst p
  have ix : q.symtab_shndx = none := by
    cases h : q.symtab_shndx with
    | none => rfl
    | some v =>
      have bad := placed.names.2.2.1
      rw [h] at bad
      contradiction
  have start := placed.adjacent ix
  have length := congrArg List.length placed.bytes
  change q.shstrtab_off.val = 4137 at start
  change q.shstrtab.val.length = 30 at length
  obtain ⟨lo, hi, aligned⟩ := placed.rows bare
  have more : SectionPlan.extra q = 4 := by
    unfold SectionPlan.extra SectionRows.one
    rw [placed.names.1, ix]
    rfl
  rw [eq, exactSize, more]
  change q.shoff.val + 64 * (1 + 4) = 4488
  omega

inductive Mode where
  | live | short | metadata | refuse | mmap
  deriving DecidableEq

def ops (mode : Mode) : Ops Unit where
  metadata _ := if mode = .metadata then .error () else .ok 0
  replace f _ _ := (false, f)
  extend _ n := if mode = .refuse then none else some (zeros n)
  mmap _ b := match mode with
    | .short => some (b.extract 0 (b.size - 1))
    | .mmap => none
    | _ => some b

theorem contract (mode : Mode) : Fresh (ops mode) () := by
  constructor
  · intro n h
    cases mode <;> simp [ops] at h <;> omega
  · intro n disk h
    simp [ops] at h
    obtain ⟨_, rfl⟩ := h
    refine ⟨by simp [zeros, ByteArray.size], ?_⟩
    intro i hi
    simp [zeros, ByteArray.size] at hi
    simp [zeros, hi]
  · intro disk b h
    cases mode <;> simp [ops] at h <;> subst b
    all_goals try exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    constructor
    · simp [ByteArray.size_extract]
    · intro i hi
      simp [ByteArray.size_extract] at hi
      simp [ByteArray.data_extract, hi]

theorem controls (mode : Mode) :
    run exampleFile budget (ops mode) () = some (match mode with
      | .live => .ready (zeros 4488)
      | .short => .mapError .tooShort
      | .metadata => .metadataError
      | .refuse => .lengthError
      | .mmap => .mapError .osError) := by
  obtain ⟨n, size, _, _, _, _, ran⟩ := settledImage _ budget _ _ (contract mode)
  rw [computed size] at ran
  rw [ran]
  cases mode <;> simp [ops, mappedOutcome, zeros, ByteArray.size, -ByteArray.size_data]

#print axioms budget
#print axioms computed
#print axioms contract
#print axioms controls
end DriverMapSettled.Cases
