import SystemLinkAudit

/-! The unwinder reads the rows of a search table from its bytes, for every kind of output. -/
namespace SystemLink.Unwind

/-- The low 32 bits of a distance. -/
def near (dest base : Nat) : Nat := (((dest : Int)-base) % 2^32).toNat

/-- Close enough for a signed 32-bit distance. -/
def Reaches (dest base : Nat) : Prop := -2^31 ≤ (dest : Int)-base ∧ (dest : Int)-base < 2^31

/-- What a file has from position `p` on: the head of a table at address `hdr` for records from `frames` on, and its rows. -/
structure Tabled (b : ByteArray) (p hdr frames : Nat) (rows : List Row) : Prop where
  form : Relr.Elf.number b p 4 = 0x3b031b01
  frames : Relr.Elf.number b (p+4) 4 = near frames (hdr+4) ∧ Reaches frames (hdr+4) ∧ frames < 2^64
  count : Relr.Elf.number b (p+8) 4 = rows.length
  code : ∀ (i : Nat) (h : i < rows.length), Relr.Elf.number b (p+12+8*i) 4 = near rows[i].1 hdr ∧ Reaches rows[i].1 hdr ∧ rows[i].1 < 2^64
  record : ∀ (i : Nat) (h : i < rows.length), Relr.Elf.number b (p+16+8*i) 4 = near rows[i].2 hdr ∧ Reaches rows[i].2 hdr ∧ rows[i].2 < 2^64

private theorem returns {dest base : Nat} (h : Reaches dest base) (small : dest < 2^64) :
    (base+near dest base+if near dest base < 2^31 then 0 else 2^64-2^32) % 2^64 = dest := by
  obtain ⟨low,high⟩ := h
  unfold near
  split <;> omega

/-- The unwinder reads the rows of the table. -/
theorem unwind_tabled {v : View} {b : ByteArray} (machine : v.machine = .x86) {s : Relr.Mapping.Segment}
    (segment : v.segments.find? (·.kind == 0x6474e550) = some s) {p : Nat} (loaded : v.offset b s.vaddr s.filesz = some p)
    {frames : Nat} {rows : List Row} (room : 12+8*rows.length ≤ s.filesz) (h : Tabled b p s.vaddr frames rows) :
    v.unwind b = some (frames,rows.toArray) := by
  have x86 : ∀ q n, v.machine.read b q n = Relr.Elf.number b q n := by rw [machine]; intro _ _; rfl
  have space : v.machine.space = 2^64 := by rw [machine]; rfl
  have enough : 12 ≤ s.filesz := by omega
  simp only [View.unwind,segment,loaded,Option.bind_eq_bind,Option.bind_some,x86,space,h.form,h.count,h.frames.1]
  rw [ite_eq_right (by simp only [Bool.or_eq_true,decide_eq_true_eq,bne_self_eq_false,Bool.false_eq_true,or_false]; omega)]
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  refine ⟨returns h.frames.2.1 h.frames.2.2,Array.ext (by simp) fun i a b => ?_⟩
  simp only [List.size_toArray] at b
  simp only [Array.getElem_map,Array.getElem_range,List.getElem_toArray,(h.code i b).1,(h.record i b).1]
  exact Prod.ext (returns (h.code i b).2.1 (h.code i b).2.2) (returns (h.record i b).2.1 (h.record i b).2.2)

#print axioms unwind_tabled
end SystemLink.Unwind
