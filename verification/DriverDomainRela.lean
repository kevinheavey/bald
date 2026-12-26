import DriverGnuDomain
import DriverPCNumber

/-! Recover the ordinary relocation tables from the byte checks, in directory
order. A bound on a RELA record concerns its storage, not its destination. -/
namespace LinkReference.Equivalence.DriverDomainRela
open DriverGnuDomain Relr.Elf Relr.Elf.Objects SystemLink
open LinkObjects (rowOffsets tablesFor offsetsOf)
open StaticRelocations (row width expand encoded)

variable {b : ByteArray} {f : FileInfo} {t s : Section}

structure Table (b : ByteArray) (t : Section) : Prop where
  kind : t.kind = 4
  stride : t.stride = 24
  whole : t.size % 24 = 0
  count : t.size / 24 ≤ 256
  fits : t.start + t.size ≤ b.size
  code : ∀ i < t.size / 24, number b (t.start + 24*i + 8) 4 = 2

/-- The check on the raw header also rules out REL and CREL. -/
theorem checked {names len p : Nat} (ok : smallSection b names len p = true)
    (kind : t.kind = number b (p+4) 4) (start : t.start = number b (p+24) 8)
    (size : t.size = number b (p+32) 8) (stride : t.stride = number b (p+56) 8)
    (rel : t.relocations = true) : Table b t := by
  unfold smallSection at ok
  simp only [← kind,← start,← size,← stride] at ok
  simp only [Section.relocations,Bool.or_eq_true,beq_iff_eq] at rel
  rcases rel with (h | h) | h
  · simp [h,and_assoc] at ok
    obtain ⟨_,_,fits,_,_,step,whole,count,codes⟩ := ok
    exact ⟨h,step,whole,count,fits,codes⟩
  · simp [h] at ok
  · simp [h,crelKind] at ok

/-- The system reader used the same non-extended section count and
64-byte header offsets as the domain check. -/
theorem directory (reg : regular b = true) (tabs : Short.Tables b f)
    (mem : t ∈ f.sections.toList) (rel : t.relocations = true) : Table b t := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at reg
  have nz : number b 60 2 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt reg.1.1.1.1.1.2)
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList,tabs.sections,Array.getElem?_map,Array.getElem?_range] at slot
  simp only [Short.readSections,Array.size_map,Array.size_range,← Short.num_eq,
    ite_eq_right nz] at slot
  split at slot
  · rename_i lt
    cases slot
    have ok := List.all_eq_true.mp reg.2 i (List.mem_range.mpr lt)
    rw [Nat.mul_comm 64 i] at ok
    refine checked ok ?_ ?_ ?_ ?_ rel
    all_goals simp only [Short.row,Format.readSection,Short.usual_number,
      Short.usual_address,← Short.num_eq,Nat.add_assoc] <;> rfl
  · contradiction

theorem unchanged (reg : regular b = true) (tabs : Short.Tables b f) :
    expand b f = .ok (b,f) := by
  have empty : f.sections.toList.filter encoded = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t mem yes
    have rel : t.relocations = true := by
      simp only [encoded,Bool.or_eq_true] at yes
      simp only [Section.relocations,Bool.or_eq_true]
      exact yes.elim Or.inr (fun h => .inl (.inr h))
    rw [encoded,(directory reg tabs mem rel).kind] at yes
    contradiction
  unfold expand
  rw [empty]
  rfl

structure Field (b : ByteArray) (p : Nat) : Prop where
  fits : p + 24 ≤ b.size
  code : number b (p+8) 4 = 2
  width : StaticRelocations.width (number b (p+8) 4) = .ok 4
  rule : Machine.rule .x86 (number b (p+8) 4) = some (.whole .relative 4 .signed)

theorem offsets (reg : regular b = true) (tabs : Short.Tables b f)
    {p : Nat} (mem : p ∈ rowOffsets f s) :
    Field b p ∧ ∃ t ∈ tablesFor f s, Table b t ∧ ∃ i < t.size / 24, p = t.start + i*24 := by
  obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp mem
  obtain ⟨mt,test⟩ := List.mem_filter.mp ht
  simp only [Bool.and_eq_true] at test
  have table := directory reg tabs mt test.2
  rw [ite_eq_left (beq_iff_eq.mpr table.kind)] at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have lt := List.mem_range.mp hi
  have code := table.code i lt
  rw [Nat.mul_comm 24 i] at code
  refine ⟨⟨?_,code,by rw [code]; rfl,by rw [code]; rfl⟩,t,ht,table,i,lt,rfl⟩
  have := table.fits
  omega

#print axioms offsets
#print axioms unchanged

end LinkReference.Equivalence.DriverDomainRela
