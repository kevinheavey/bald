import DriverMapReturn

namespace DriverMapReturn
open DriverMapExtract DriverFreshZeros LinkRoutes

private def image (sym : Nat) : Request := ⟨8192, sym, 4096, none⟩

private theorem extension (n : Nat) (bound : n < 2^63) :
    FreshFile n (resize ByteArray.empty n) := by
  exact ⟨bound, by simp [resize, ByteArray.size], fun _ _ => rfl⟩

/-- A two-page fresh file, a 2 KiB tail and no helper or overlay. -/
theorem ordinary :
    let b := resize ByteArray.empty 8192
    let r := image 6144
    Small r ∧ FreshFile 8192 b ∧
    project r (some b) = some (.ok false false) ∧
    (project r (some b) >>= touches) = some [] ∧
    visible r b = mapped 8192 8192 [] ∧
    visible r b = some (zeros 8192) ∧
    (b.extract 0 8192).extract 6144 8192 = zeros 2048 := by
  have h : Small (image 6144) := by simp [Small, Ordinary, image]
  have file := extension 8192 (by decide)
  obtain ⟨ok, idle, same, fresh, tail⟩ :=
    mappedReturn _ h file (by decide) (by decide)
  exact ⟨h, file, ok, idle, same, fresh, (tail 0 2048 (by decide)).2⟩

/-- The offset check precedes OS errors, and an OS success one byte
short cannot reach a writer. Also check the exact symbol end at EOF. -/
theorem controls :
    project (image 8193) (some (resize ByteArray.empty 8192)) = some .invalid ∧
    project (image 8193) none = some .invalid ∧
    project (image 6144) none = some .osError ∧
    project (image 6144) (some (resize ByteArray.empty 8191)) = some .tooShort ∧
    visible (image 6144) (resize ByteArray.empty 8191) = none ∧
    project (image 8192) (some (resize ByteArray.empty 16384)) = some (.ok false false) := by
  have short := handoff (image 6144) (by simp [Small, Ordinary, image])
    (extension 8191 (by decide)) (by decide)
  rw [ite_eq_left (by decide)] at short
  refine ⟨?_, ?_, ?_, short.1, short.2, ?_⟩
  all_goals
    rw [classify _ (by simp [Small, Ordinary, image])]
    simp [image, resize, ByteArray.size]

#print axioms ordinary
#print axioms controls
end DriverMapReturn
