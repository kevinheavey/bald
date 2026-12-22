import LinkReferenceCanonical
import LinkReferenceRuntime

/-! Read back all padding inside packed loads, including alignment gaps
that do not belong to any input section. -/
namespace LinkReference.Packing
open LinkObjects LinkPlan Relr.Mapping Relr.Elf

variable {j : Job} {b : ByteArray} {r : Region} {a : Nat}

theorem segment_mem (image : Executable j b) (m : r ∈ regions j) :
    r.load ∈ segments b := by
  rw [segments,programTable image]
  exact List.mem_map_of_mem (a := (r.program : Program))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))))

/-- The whole tail is zero, even before the first NOBITS input and
between the NOBITS sections of a shared load. No file byte backs it. -/
theorem zero_tail (ok : Supported j) (image : Executable j b) (m : r ∈ regions j)
    (lo : r.backed ≤ a) (hi : a < r.stop) :
    offsetOf (segments b) a = none ∧ loadedByte (segments b) (bytes b) a = some 0 := by
  apply bss (mapped (implements image ok).1) (segment_mem image m) rfl
  · change r.addr + (r.backed - r.addr) ≤ a
    rwa [Nat.add_sub_of_le r.extents.2.1]
  · change a < r.addr + (r.stop - r.addr)
    rwa [Nat.add_sub_of_le (Nat.le_trans r.extents.2.1 r.extents.2.2)]

/-- When the load starts with a NOBITS group its entire extent,
including any gaps before later groups, is anonymous zero storage. -/
theorem zero_load (ok : Supported j) (image : Executable j b) (m : r ∈ regions j)
    (zero : r.run.first.zero) :
    r.load ∈ segments b ∧ r.load.filesz = 0 ∧
    ∀ v, r.addr ≤ v → v < r.stop →
      offsetOf (segments b) v = none ∧ loadedByte (segments b) (bytes b) v = some 0 := by
  have empty : r.backed = r.addr := by
    simp [Region.backed,Region.sections,Run.groups,arrange,limit,locate,zero]
  refine ⟨segment_mem image m,by simp [Region.load,empty],?_⟩
  intro v lo hi
  exact zero_tail ok image m (empty.symm ▸ lo) hi

/-- Exclude both initialized input spans and the instructions filling
a gap between startup fragments. No output bytes enter this definition. -/
def Gap (j : Job) (a : Nat) : Prop :=
  (∀ s ∈ slots j, s.part.zeroFill = false → a < s.piece.addr ∨ s.piece.stop ≤ a) ∧
  ∀ r ∈ regions j, r.addr ≤ a → a < r.backed →
    ∀ c ∈ (directory j).fill, c.stop ≤ r.file + (a-r.addr) ∨ r.file + (a-r.addr) < c.pos

private theorem unclaimed (ok : Supported j) (built : build j = some b) (gap : Gap j a)
    {p : Nat} (lo : beginAt j ≤ p) (hi : p < fileEnd j)
    (outside : ∀ c ∈ (directory j).fill, c.stop ≤ p ∨ p < c.pos)
    (off : offsetOf (segments b) a = some p) : ¬ Canonical.claimed j p := by
  have safe := (phases.mp built).1
  rintro (⟨c,mem,start,stop⟩ | ⟨f,mem,start,stop⟩)
  · rcases List.mem_append.mp mem with head | tail
    · exact Nat.not_lt_of_ge (Nat.le_trans (safe.1 c head) lo) stop
    rcases List.mem_append.mp tail with fill | rest
    · exact (outside c fill).elim (fun h => Nat.not_lt_of_ge h stop)
        (fun h => Nat.not_lt_of_ge start h)
    · exact Nat.not_lt_of_ge (Nat.le_trans (safe.2.1 c rest) start) hi
  obtain ⟨site,live,rfl⟩ := List.mem_map.mp mem
  have image := build_correct built
  have valid := implements image ok
  let f := LinkPlan.place (layout j) (oracle j.source.input) site
  change f.file ≤ p at start
  change p < f.file + f.width at stop
  have inner : p - f.file < f.width := by omega
  have pos := (loaded_range (mapped valid.1) (loaded valid ok live).1
    (bytes b) _ inner).1
  rw [Nat.add_sub_of_le start] at pos
  have eq := offsetOf_injective (mapped valid.1) off pos
  obtain ⟨part,active,id,disk,fit⟩ := ok.2.2.2.2.2 site live
  obtain ⟨s,mem,rfl⟩ := slot_for active
  have outside := gap.1 s mem disk
  change a = (atId (layout j) site.owner).address + site.offset + (p - f.file) at eq
  rw [← id,address image.2.placed mem] at eq
  change a = s.piece.addr + site.offset + (p - f.file) at eq
  change p - f.file < site.kind.form.width at inner
  change site.offset + site.kind.form.width ≤ s.piece.part.size at fit
  unfold Piece.stop at outside
  omega

/-- In an emitted file, every resident address in a packed region
outside initialized inputs and their startup instructions starts at zero. This covers both the
file-backed padding and the entire virtual tail. -/
theorem zero_gap (ok : Supported j) (built : build j = some b) (m : r ∈ regions j)
    (lo : r.addr ≤ a) (hi : a < r.stop) (gap : Gap j a) :
    loadedByte (segments b) (bytes b) a = some 0 := by
  have image := build_correct built
  rcases Nat.lt_or_ge a r.backed with disk | tail
  case inr => exact (zero_tail ok image m tail hi).2
  have valid := mapped (implements image ok).1
  let p := r.file + (a - r.addr)
  have span : mapRange (segments b) b.size a 1 = some p := by
    apply (certified_iff valid).mpr
    refine ⟨r.load,segment_mem image m,rfl,lo,?_,?_,rfl⟩
    all_goals simp only [Region.load,Nat.add_sub_of_le r.extents.2.1]; omega
  obtain ⟨off,size⟩ := mapRange_sound span
  obtain ⟨_,left,_,right⟩ := bounds m
  change r.fileStop ≤ fileEnd j at right
  have low : beginAt j ≤ p := Nat.le_trans left (Nat.le_add_right ..)
  have high : p < fileEnd j := by unfold p; unfold Region.fileStop at right; omega
  have zero := Canonical.padding built p (by omega) (unclaimed ok built gap low high (gap.2 r m lo disk) off)
  simpa only [Nat.add_zero,zero] using (loaded_range valid span (bytes b) 0 (by decide)).2

end LinkReference.Packing
