import DriverProtectPairCore
import DriverNoInterpreter

/-! Ordinary GNU ET_EXEC with page-aligned loads and GNU_STACK. The
PC32 pair has no PT_PHDR. Its first load covers the entire table. -/
namespace LinkReference.Equivalence.DriverPairHeaders
open SystemLink SystemLink.Meaning Relr.Elf
open DriverProtectPair DriverNoInterpreter
open DriverLoadAlign (rows)

variable {b : ByteArray} {c : Case}

/-- A nonempty load cannot be both writable and executable. Use its
first byte twice, so this works even with only one load. -/
theorem flags {hs : List SystemLink.Stages.Header} (safe : wx hs = true)
    {s : Relr.Mapping.Segment} {f a : Nat} (mem : (s,f,a) ∈ hs)
    (load : s.kind = 1) (live : s.memsz ≠ 0) : f &&& 3 ≠ 3 := by
  intro bad
  have bit (k : Nat) (mask : 3 &&& k = k) : f &&& k = k := by
    calc
      _ = (f &&& 3) &&& k := by rw [Nat.and_assoc,mask]
      _ = k := by rw [bad,mask]
  have x := bit 1 rfl
  have w := bit 2 rfl
  exact differentPages (a := s.vaddr) (b := s.vaddr) safe mem load (by omega)
    mem load (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega) rfl

/-- Readability is independent of W^X. The stack is non-executable. -/
def Ordinary (h : SystemLink.Stages.Header) : Prop :=
  (h.1.kind = 1 ∧ h.2.1 &&& 4 ≠ 0 ∧ h.2.2 = 4096 ∧
    h.1.vaddr % 4096 = h.1.offset % 4096) ∨
  (h.1.kind = 0x6474e551 ∧ h.2.1 &&& 1 = 0)

theorem segments {p : Nat} (read : File.open b (some (p,p)) = .ok c.file) :
    c.view.segments = (rows b).map Prod.fst := by
  obtain ⟨_,seen,_,_⟩ := DriverNoChangeBytes.reader read
  rw [Case.view,← (DriverLoadAlign.opened read).1,seen.access,seen.segments,List.map_map]
  rfl

set_option maxHeartbeats 1500000 in
theorem ofRows {p : Nat} (read : File.open b (some (p,p)) = .ok c.file)
    (safe : wx (rows b) = true) (absent : NoInterp b) (fixed : number b 16 2 = 2)
    (stack : c.options.execStack = false)
    (cover : ∃ h ∈ rows b, h.1.kind = 1 ∧ h.1.offset ≤ number b 32 8 ∧
      number b 32 8 + 56 * number b 56 2 ≤ h.1.offset + h.1.filesz)
    (gnu : ∃ h ∈ rows b, h.1.kind = 0x6474e551)
    (ordinary : ∀ h ∈ rows b, Ordinary h) :
    c.headers = true ∧ c.stepped = true := by
  have access : c.view.access = rows b := (DriverLoadAlign.opened read).1
  have kind : c.view.kind = 2 := (DriverLoadAlign.opened read).2.trans fixed
  have bare : c.view.interp = none := (noInterp_iff read).mpr absent
  have bytes : c.bytes = b := (DriverNoChangeBytes.reader read).1
  constructor
  · unfold Case.headers
    rw [access,segments read,bytes]
    simp only [Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨⟨⟨.inr ?_,.inr ?_⟩,.inl (.inr (by rw [bare]; rfl))⟩,List.all_eq_true.mpr ?_⟩
    · obtain ⟨h,m,k,lo,hi⟩ := cover
      exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨h,m,rfl⟩,by simp [k,lo,hi]⟩
    · obtain ⟨h,m,k⟩ := gnu
      exact List.any_eq_true.mpr ⟨_,m,by simp [k]⟩
    · rintro ⟨s,f,a⟩ m
      have row := ordinary _ m
      simp only [Ordinary] at row
      rcases row with ⟨k,r,_,_⟩ | ⟨k,nx⟩
      · by_cases z : s.memsz = 0
        · simp [k,z]
        · simp [k,r,flags safe m k z]
      · simp [k,nx,stack]
  · rw [Case.stepped,access,List.all_eq_true]
    rintro ⟨s,f,a⟩ m
    have row := ordinary _ m
    simp only [Ordinary] at row
    rcases row with ⟨k,_,align,same⟩ | ⟨k,_⟩
    · simp [k,align,same,kind]
    · simp [k]

#print axioms ofRows
end LinkReference.Equivalence.DriverPairHeaders
