import DriverImageRanges

/-! Boundary checks quantified over the same bytes and rows as written. -/
namespace LinkReference.Equivalence.DriverImageRanges
open SystemLink.Meaning Relr.Mapping DriverPositiveExample

variable {b : ByteArray} {f : File} {s : Segment}

/-- A nonempty file prefix ending one byte beyond the output is impossible,
even if there is plenty of memory. -/
example (nonempty : 0 < s.filesz) (short : b.size + 1 = s.offset + s.filesz) :
    ¬ Coverage b f s := by
  intro h
  have := h.disk
  omega

example (bad : s.memsz < s.filesz) : ¬ Coverage b f s :=
  fun h => Nat.not_le_of_gt bad h.room

/-- The two adjacent bytes on opposite sides of the boundary. -/
example (h : Coverage b f s) (backed : 0 < s.filesz) (tail : s.filesz < s.memsz) :
    f.view.offset b (s.vaddr+(s.filesz-1)) 1 = some (s.offset+(s.filesz-1)) ∧
    offsetOf f.view.segments (s.vaddr+s.filesz) = none ∧
    loadedByte f.view.segments (Relr.Elf.bytes b) (s.vaddr+s.filesz) = some 0 :=
  ⟨(h.backed (s.filesz-1) 1 (by omega) (by omega)).2.1,h.tail _ (Nat.le_refl _) tail⟩

/-- No disk read at the first byte of a BSS-only load. -/
example (h : Coverage b f s) (empty : s.filesz = 0) (live : 0 < s.memsz) :
    offsetOf f.view.segments s.vaddr = none ∧
    loadedByte f.view.segments (Relr.Elf.bytes b) s.vaddr = some 0 := by
  simpa using h.tail 0 (by omega) live

/-- Adding a stray start does not change the
pilot’s symbol definitions. -/
example (extra : List Section) (w : SystemLink.Meaning.Places) (addr : Nat) :
    (Case.mk (PC.program.grown extra)
      {w with edge := w.edge.insert "__start_unused" addr} f).ranges = true :=
  ranges ..

end LinkReference.Equivalence.DriverImageRanges
