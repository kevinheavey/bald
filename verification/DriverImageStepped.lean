import DriverMappedHeaders
import LinkReferenceTlsAudit

/-! The fixed x86-64 branch of the ordered address pass. Keep the native
segment type abstract so that the system reader need not import generated
Rust types. The ordered equality is on whole program headers, before
discarding physical addresses or filtering the reader's access list. -/
namespace LinkReference.Equivalence.DriverImageStepped
open SystemLink.Meaning

/-- The alignment mask from BaldStage.Sound alone also admits zero and
subpage powers. The lower bound comes from Addresses.step. -/
theorem alignment {a : Nat} (floor : 4096 ≤ a) (mask : a &&& (a-1) = 0) :
    a % 4096 = 0 ∧ 2^a.log2 = a := by
  obtain ⟨k,rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega : a ≠ 0)).mp mask
  have dvd : 2^12 ∣ 2^k := (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr floor
  exact ⟨Nat.mod_eq_zero_of_dvd dvd,by rw [Nat.log2_two_pow]⟩

variable {b : ByteArray} {f : File} {startup : Option (Nat × Nat)}

/-- Read the very table covered by DriverProductionHeaders.Readback.
The empty block in DriverAddressPass.addresses makes Table.tls end in [].
Non-LOAD rows may occur anywhere, including between two equal LOADs. -/
theorem ofReadback (headers : DriverOpenStatic.Headers b)
    (fixed : Relr.Elf.number b 16 2 = 2) (tls : Tls.Audit.headerRows b = [])
    {ls : List Program} (loaded : (loads b).filter (·.segment.kind == 1) = ls)
    (floor : ∀ h ∈ ls, 4096 ≤ h.align)
    (mask : ∀ h ∈ ls, h.align &&& (h.align-1) = 0)
    (same : ∀ h ∈ ls, h.segment.offset % max 1 h.align = h.segment.vaddr % max 1 h.align)
    (opened : File.open b startup = .ok f) (p : Selection) (w : Places) :
    (Case.mk p w f).stepped = true := by
  have absent := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp tls)
  obtain ⟨access,kind⟩ := DriverLoadAlign.opened opened
  simp only [Case.stepped,Case.view,access,DriverMappedHeaders.access headers,kind,fixed,
    List.all_eq_true,List.forall_mem_map]
  intro h m
  have noTLS : h.segment.kind ≠ 7 := fun e => absent h m (beq_iff_eq.mpr e)
  by_cases load : h.segment.kind = 1
  · have mem : h ∈ ls := loaded ▸ List.mem_filter.mpr ⟨m,beq_iff_eq.mpr load⟩
    have low := floor h mem
    obtain ⟨page,power⟩ := alignment low (mask h mem)
    have congruent := (same h mem).symm
    rw [Nat.max_eq_right (by omega : 1 ≤ h.align)] at congruent
    simp [load,page,power,congruent]
  · simp [load,noTLS]

/-- Instantiate with the segments and program projection of
`a := DriverAddressPass.addresses seed ys result` and `raw := fun g => g.align.val`.
The step equation is then reflexive, including the zero-file fallback.
For `read := run.read grows` from DriverProductionHeaders.Execution, use
`read.headers`, `read.kind`, `read.table.tls`, `read.table.loaded` and the
power and align projections of `run.1.segments`. No choice of places, growth
or startup point is made here. -/
theorem ordered {α : Type} (segments : List α) (program : α → Program) (raw : α → Nat)
    (step : ∀ g, (program g).align =
      if (program g).segment.filesz = 0 ∧ ¬max 4096 (raw g) ∣ (program g).segment.vaddr
      then 4096 else max 4096 (raw g))
    (headers : DriverOpenStatic.Headers b) (fixed : Relr.Elf.number b 16 2 = 2)
    (tls : Tls.Audit.headerRows b = [])
    (loaded : (loads b).filter (·.segment.kind == 1) = segments.map program)
    (mask : ∀ h ∈ segments.map program, h.align &&& (h.align-1) = 0)
    (same : ∀ h ∈ segments.map program,
      h.segment.offset % max 1 h.align = h.segment.vaddr % max 1 h.align)
    (p : Selection) (w : Places) (opened : File.open b w.startup = .ok f) :
    (Case.mk p w f).stepped = true := by
  refine ofReadback headers fixed tls loaded ?_ mask same opened p w
  rw [List.forall_mem_map]
  intro g _
  rw [step]
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

#print axioms alignment
#print axioms ofReadback
#print axioms ordered
end LinkReference.Equivalence.DriverImageStepped
