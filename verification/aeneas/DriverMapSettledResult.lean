import DriverMapSettled

namespace DriverMapSettled
open DriverMapExtract DriverMapReturn LinkRoutes

/-- Local file contracts only. Metadata of the originally empty file
may fail. A short slice is allowed here so refusal is observable. -/
structure Fresh {F : Type} (ops : Ops F) (file : F) : Prop where
  empty : ∀ n, ops.metadata file = .ok n → n = 0
  resized : ∀ n disk, ops.extend file n = some disk → Extension n disk
  offsetZero : ∀ disk b, ops.mmap file disk = some b → AtZero disk b

variable {F : Type}

def mappedOutcome (disk : ByteArray) (n : Nat) : Option ByteArray → Exit
  | none => .mapError .osError
  | some b => if b.size < disk.size then .mapError .tooShort else .ready (zeros n)

theorem afterResize (s : Source) (n : Nat)
    (small : Small ⟨n, s.sym, s.sectionBytes, none⟩) (sym : s.sym ≤ n)
    (disk : ByteArray) (extended : Extension n disk) (os : Option ByteArray)
    (contract : ∀ b, os = some b → AtZero disk b) :
    mappedExit s n os .ready (.propagated .map) =
      some (mappedOutcome disk n os) := by
  let r : Request := ⟨n, s.sym, s.sectionBytes, none⟩
  cases os with
  | none =>
    have no : project r none = some .osError := by
      rw [classify r small, ite_eq_right (Nat.not_lt.mpr sym)]
    unfold mappedExit
    dsimp only
    rw [no]
    rfl
  | some b =>
    have mapping := contract b rfl
    by_cases missing : b.size < disk.size
    · have err := (short small sym extended mapping missing).1
      simp [mappedOutcome, mappedExit, err, missing, guard]
    · have eq := Nat.le_antisymm mapping.contained (Nat.le_of_not_gt missing)
      obtain ⟨_, ok, _, _, _, _, shown⟩ := whole small sym extended mapping eq
      simp [mappedOutcome, mappedExit, ok, shown, missing, guard]

/-- No wrapping in the alignment numerator or in either table-end
addition. The checked and wrapping ULLBC operations therefore agree. -/
theorem arithmetic (s : Source) (h : Fits s) :
    s.dataEnd + 7 < 2^64 ∧ s.dataEnd ≤ s.sym ∧ s.sym < s.dataEnd + 8 ∧
    s.sym % 8 = 0 ∧ s.sym + s.symBytes < 2^64 ∧ s.last < 2^64 := by
  have bound := h.2
  unfold Source.last Source.sym at *
  omega

/-- The same extracted size indexes set_len and the writer view. No
success, total or capacity is supplied as a hypothesis. -/
theorem settledImage (s : Source) (h : Fits s) (ops : Ops F) (file : F)
    (fresh : Fresh ops file) :
    ∃ n, fileSize (tables s h) = .ok n ∧ 0 < n.val ∧ n.val < 65536 ∧
      s.dataEnd ≤ s.sym ∧ s.sym ≤ n.val ∧
      run s h ops file = some (match ops.metadata file with
        | .error _ => .metadataError
        | .ok _ => match ops.extend file n.val with
          | none => .lengthError
          | some disk => mappedOutcome disk n.val (ops.mmap file disk)) := by
  have aligned := (arithmetic s h).2.1
  cases measured : ops.metadata file with
  | error e =>
    obtain ⟨n, size, pos, small, fits, _⟩ := smallSize _ (regular s h)
    exact ⟨n, size, pos, small, aligned, fits, metadataFailure s h ops file measured⟩
  | ok len =>
    have empty := fresh.empty len measured
    subst len
    obtain ⟨n, size, _, small, sym, ran⟩ := transfer s h ops file measured
    refine ⟨n, size, small.1.1, small.2.2, aligned, sym, ?_⟩
    rw [ran]
    cases ext : ops.extend file n.val with
    | none => rfl
    | some disk =>
      exact afterResize s n.val small sym disk (fresh.resized _ _ ext) _ (fresh.offsetZero disk)

/-- Specialize the defensive result to the ordinary map_mut contract.
There is no success hypothesis and no comparison of total to capacity
in the assumptions or in the returned classification. -/
theorem wholeImage (s : Source) (h : Fits s) (ops : Ops F) (file : F)
    (fresh : Fresh ops file)
    (spans : ∀ disk b, ops.mmap file disk = some b → b.size = disk.size) :
    ∃ n, fileSize (tables s h) = .ok n ∧
      run s h ops file = some (match ops.metadata file with
        | .error _ => .metadataError
        | .ok _ => match ops.extend file n.val with
          | none => .lengthError
          | some disk => match ops.mmap file disk with
            | none => .mapError .osError
            | some _ => .ready (zeros n.val)) := by
  obtain ⟨n, size, _, _, _, _, result⟩ := settledImage s h ops file fresh
  refine ⟨n, size, ?_⟩
  rw [result]
  cases ops.metadata file with
  | error _ => rfl
  | ok _ =>
    cases ops.extend file n.val with
    | none => rfl
    | some disk =>
      cases os : ops.mmap file disk with
      | none => simp [os, mappedOutcome]
      | some b => simp [os, mappedOutcome, spans disk b os]

#print axioms arithmetic
#print axioms wholeImage
#print axioms afterResize
#print axioms settledImage
end DriverMapSettled
