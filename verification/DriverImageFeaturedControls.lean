import DriverImageFeaturedStores

/-! Exercise the header job alone. These buffers are not ELF witnesses.
The identical LOADs deliberately put the stack in the middle. -/
namespace DriverImageFeatured.Controls
open DriverWriters LinkRoutes Relr.Elf LinkReference
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def row (k : Nat) := digits 4 k ++ List.replicate 52 (0 : UInt8)

private def mid (k : Nat) :=
  List.replicate 32 (0 : UInt8) ++ digits 8 64 ++ List.replicate 14 0 ++
    digits 2 56 ++ digits 2 3 ++ List.replicate 6 0 ++ [1,k,1].flatMap row ++ [42]

private def job (k : Nat) := emit 0 ((mid k).take (64 + 56 * 3))

theorem repeated : Front 2 (job 0x6474e551) := by
  apply Front.ofRows row (by intro k; simp [row,digits_length]) (rows := [1,0x6474e551,1])
    (a := List.replicate 32 0) (d := List.replicate 14 0)
    (e := List.replicate 6 0) (rest := [42])
  · rfl
  · decide
  · exact ⟨0x6474e551,by simp,List.replicate 52 0,rfl⟩
  all_goals rfl

/-- Changing only the low byte of PT_GNU_STACK to PT_GNU_PROPERTY
preserves the locator, count and both LOADs, but loses the store witness. -/
theorem replaced : ¬ Front 2 (job 0x6474e553) := by
  intro front
  have safe : ∀ x ∈ job 0x6474e553, x.1 < (zeros 232).size := by
    intro x mem
    have lim := (emit_range mem).2
    rw [List.length_take] at lim
    change x.1 < 232
    omega
  obtain ⟨_,r,m,k⟩ := front.read safe
  have tags : (loads (write (zeros 232) (job 0x6474e553))).map (·.segment.kind) =
      [1,0x6474e553,1] := by decide +kernel
  have hit : 0x6474e551 ∈ (loads (write (zeros 232) (job 0x6474e553))).map (·.segment.kind) :=
    List.mem_map.mpr ⟨r,m,k⟩
  rw [tags] at hit
  simp at hit

#print axioms repeated
#print axioms replaced
end DriverImageFeatured.Controls
