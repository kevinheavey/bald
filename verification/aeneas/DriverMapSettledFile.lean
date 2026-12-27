import DriverMapReturn

/-! OS boundary for the fresh regular file. The caller owns the file
exclusively. Between metadata, set_len and map_mut there is no other
change to the inode or its bytes. Failure of any of the three operations
is possible. The following postconditions apply only on success. -/
namespace DriverMapSettled
open DriverMapExtract DriverMapReturn DriverFreshZeros LinkRoutes

/-- Successful set_len on a file of length zero. -/
structure Extension (n : Nat) (disk : ByteArray) : Prop where
  length : disk.size = n
  exposed : ∀ i < disk.size, disk.data[i]? = some 0

/-- The observed MmapMut starts at file offset zero. Allow a partial
slice to test the defensive length check. The ordinary whole-file
contract additionally says the mapping spans the file. -/
structure AtZero (disk mem : ByteArray) : Prop where
  contained : mem.size ≤ disk.size
  reads : ∀ i < mem.size, mem.data[i]? = disk.data[i]?

variable {r : Request} {disk mem : ByteArray}

theorem freshFile (small : Small r) (extended : Extension r.total disk)
    (mapping : AtZero disk mem) : FreshFile mem.size mem := by
  have len := extended.length
  have inFile := mapping.contained
  have limit := small.2.2
  refine ⟨by omega, rfl, ?_⟩
  intro i hi
  rw [mapping.reads i hi, extended.exposed i (by omega)]
  simp [resize, hi]

/-- Coverage follows from set_len and whole-file mmap, with no caller
capacity argument. The touch list comes from the returned worker field. -/
theorem whole (small : Small r) (sym : r.sym ≤ r.total)
    (extended : Extension r.total disk) (mapping : AtZero disk mem)
    (spans : mem.size = disk.size) :
    mem.size = r.total ∧ project r (some mem) = some (.ok false false) ∧
    ∃ ts, (project r (some mem) >>= touches) = some ts ∧
      (∀ i ∈ ts, i < r.total ∧ i < mem.size) ∧
      visible r mem = mapped mem.size r.total ts ∧
      visible r mem = some (zeros r.total) := by
  have len := spans.trans extended.length
  have result := handoff r small (freshFile small extended mapping) sym
  rw [ite_eq_right (by omega)] at result
  obtain ⟨ts, ok, worker, safe, view, zero⟩ := result
  exact ⟨len, ok, ts, worker, safe, view, view.trans zero⟩

theorem short (small : Small r) (sym : r.sym ≤ r.total)
    (extended : Extension r.total disk) (mapping : AtZero disk mem)
    (missing : mem.size < disk.size) :
    project r (some mem) = some .tooShort ∧ visible r mem = none := by
  rw [extended.length] at missing
  have result := handoff r small (freshFile small extended mapping) sym
  rwa [ite_eq_left missing] at result

#print axioms freshFile
#print axioms whole
#print axioms short
end DriverMapSettled
