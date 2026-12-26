import ImagePlaces

/-! File offsets for the static writer. A zero room can have file bytes
at a translated address different from its nominal section offset. -/
namespace DriverExtent
open SystemLink.Stages

variable {i : LayoutImage} {rooms : Array LayoutRoom} {q : Setting}

structure Checked (i : LayoutImage) (rooms : Array LayoutRoom) : Prop where
  mapped : i.mapped rooms = true
  paged : i.paged = true
  front : 64 + i.table.2 ≤ i.finish

theorem load (pages : i.paged = true) {h : Header} (mem : h ∈ i.loads)
    (pos : 0 < h.1.filesz) : h.1.offset + h.1.filesz ≤ i.finish := by
  have bound := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pages).1 h mem
  simpa [Nat.ne_of_gt pos] using (Bool.and_eq_true_iff.mp bound).2

theorem checked (mapped : i.mapped rooms = true) (pages : i.paged = true)
    (exe : q.shared = false) (desc : i.described q = true) : Checked i rooms := by
  refine ⟨mapped,pages,?_⟩
  have table := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp desc).1).1).1
  simp only [exe,Bool.false_or,List.any_eq_true] at table
  obtain ⟨h,mem,covers⟩ := table
  have present : i.headers ≠ [] := by
    intro e
    simp [LayoutImage.loads,e] at mem
  have : 0 < i.headers.length := by cases h : i.headers <;> simp_all
  simp only [Bool.and_eq_true,decide_eq_true_eq] at covers
  have end_ := load pages mem (by omega)
  unfold LayoutImage.table
  omega

theorem Checked.fits (ok : Checked i rooms) {r : LayoutRoom} {p : Place}
    (mem : (r,p) ∈ i.solid rooms) (init : r.zero = false) : p.offset + p.size ≤ i.finish := by
  have pos : p.size ≠ 0 := by
    simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
  have stored := List.all_eq_true.mp ok.mapped (r,p) mem
  simp only [init,Bool.false_or,List.any_eq_true] at stored
  obtain ⟨h,m,hit⟩ := stored
  simp only [LayoutImage.stored,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  have := load ok.paged m (by omega)
  omega

theorem Checked.filed (ok : Checked i rooms) {r : LayoutRoom} {p : Place} {off n : Nat}
    (mem : (r,p) ∈ i.solid rooms) (span : i.filed r p = some (off,n)) : off + n ≤ i.finish := by
  cases z : r.zero with
  | false =>
    simp [LayoutImage.filed,z] at span
    rw [← span.1,← span.2]
    exact ok.fits mem z
  | true =>
    have pos : p.size ≠ 0 := by
      simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
    simp only [LayoutImage.filed,z,Bool.not_true,ite_false,Bool.false_eq_true] at span
    obtain ⟨h,m,hit⟩ := List.exists_of_findSome?_eq_some span
    split at hit
    · rename_i covers
      simp only [Bool.and_eq_true,decide_eq_true_eq] at covers
      simp only [Option.some.injEq,Prod.mk.injEq] at hit
      have := load ok.paged m (by omega)
      omega
    · contradiction

end DriverExtent
