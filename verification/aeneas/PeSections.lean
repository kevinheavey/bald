import PeHeaderStage

/-! Windows reads the section table of the finished file as Bald planned it: each region has the address, size and place in the file of the
output section that the order names there. The stages of the claim about PE links that look at the contents of a section start from this
(clanker-docs/pe-link-claim.md). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore HeaderEncode HeaderWrites PeHeaderStage
open PeLink
namespace PeSections

/-- What a region says of a section of the plan: its place in memory, and in the file if it has anything there. -/
structure Of (r : CoreLink.Region) (os : bald_pe_write_plan.OutSec) : Prop where
  address : r.address = os.rva.val
  /-- A loader takes the size in the file for a section of size zero. -/
  size : r.size = if os.size.val = 0 then r.stored else os.size.val
  stored : ∃ raw : Std.U64, bald_pe_write_plan.OutSec.raw_size os = ok raw ∧ (raw.val = 0 → r.stored = 0) ∧
    (raw.val ≠ 0 → raw.val ≤ r.stored ∧ r.offset = os.file_off.val)

/-- **The regions are the sections of the plan, in the order that the writer got.** -/
theorem regions_read {file file' : Slice Std.U8} {i : HeaderInputs} {b : ByteArray} {x : PeLink.Meaning.Output} {r : Runtime}
    (program : Program i.dos_stub) (run : write_headers_inner file i = ok (.Ok (),file')) (finished : Finished i file' b) (formed : PeLink.Meaning.Formed x r b) :
    x.view.regions.size = i.section_order.val.length ∧
      ∀ (k : Nat) id, i.section_order.val[k]? = some id → ∃ os region, i.output_sections.val[id.val]? = some os ∧ x.view.regions[k]? = some region ∧ Of region os := by
  obtain ⟨_,at_,coff_,_⟩ := headers_exact file file' i program run
  have rows := sections_exact file file' i program run
  obtain ⟨past,_,_⟩ := offset_past i.options.gnu_ld program
  dsimp only [Finished] at finished
  generalize offset i.dos_stub i.options.gnu_ld = pe at *
  have here : ∀ p n, (∀ j, p ≤ j → j < p+n → j < table i pe + 40 * i.section_order.val.length ∧ ¬ Later i pe j) → Relr.Elf.number b p n = num file'.val p n :=
    fun p n h => same b _ n p fun j lo hi => finished j (h j lo hi).1 (h j lo hi).2
  have low : tail i = 88 ∨ tail i = 104 := by unfold tail; split <;> simp
  have within : ∀ p n, p+n ≤ table i pe → (p+n ≤ pe+8 ∨ pe+20 ≤ p ∧ p+n ≤ pe+88) → Relr.Elf.number b p n = num file'.val p n := by
    intro p n top ok
    refine here p n fun j lo hi => ⟨by omega,?_⟩
    rintro (h | h | ⟨k,h⟩) <;> omega
  have sig : signature b = pe := by
    unfold signature
    rw [within _ _ (by unfold table; omega) (.inl (by omega)),at_]
  have coffs : ∀ p n v, (p,n,v) ∈ HeaderFields.coff i.options (narrow_image i.options.image) i.section_order.val.length → p+n ≤ 8 ∨ 20 ≤ p ∧ p+n ≤ 24 →
      Relr.Elf.number b (pe+p) n = v := by
    intro p n v m ok
    rw [within _ _ (by unfold table; omega) (by omega)]
    exact coff_ _ m
  have size : Relr.Elf.number b (signature b+6) 2 = i.section_order.val.length := by
    rw [sig]; exact coffs 6 2 _ (by simp [HeaderFields.coff]) (.inl (by omega))
  have start : sectionTable b = table i pe := by
    unfold sectionTable PeLink.optional
    rw [sig,coffs 20 2 _ (by simp only [HeaderFields.coff]; simp; rfl) (.inr (by omega))]
    unfold table tail
    split <;> omega
  have regions : x.view.regions = (Array.range i.section_order.val.length).map fun k => sectionRow b (table i pe+40*k) := by
    have := congrArg View.regions formed.sound.framed.read
    rw [← size,← start]; exact this
  refine ⟨by simp [regions],fun k id is => ?_⟩
  have lt : k < i.section_order.val.length := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨os,s,there,told,n8,n12,n16,n20⟩ := rows k id is
  refine ⟨os,sectionRow b (table i pe+40*k),there,by simp [regions,lt],?_⟩
  have row : ∀ d, 8 ≤ d → d+4 ≤ 40 → Relr.Elf.number b (table i pe+40*k+d) 4 = num file'.val (table i pe+40*k+d) 4 := by
    intro d lo hi
    refine here _ _ fun j lo hi => ⟨by omega,?_⟩
    unfold table at lo hi
    rintro (h | h | ⟨k',h⟩)
    · omega
    · omega
    · unfold table at h; omega
  change num file'.val (table i pe+40*k+8) 4 = _ at n8
  change num file'.val (table i pe+40*k+12) 4 = _ at n12
  change num file'.val (table i pe+40*k+16) 4 = _ at n16
  change num file'.val (table i pe+40*k+20) 4 = _ at n20
  rw [← row 8 (by omega) (by omega)] at n8
  rw [← row 12 (by omega) (by omega)] at n12
  rw [← row 16 (by omega) (by omega)] at n16
  rw [← row 20 (by omega) (by omega)] at n20
  obtain ⟨raw,is_,none_,some_⟩ := told.raw
  refine ⟨n12.trans told.rva,?_,raw,is_,fun z => n16.trans (none_ z),
    fun nz => ⟨Nat.le_trans (some_ nz).1 (Nat.le_of_eq n16.symm),n20.trans (some_ nz).2⟩⟩
  change (if Relr.Elf.number b (table i pe+40*k+8) 4 = 0 then Relr.Elf.number b (table i pe+40*k+16) 4 else Relr.Elf.number b (table i pe+40*k+8) 4) = _
  rw [n8,told.size]; rfl

#print axioms regions_read
end PeSections
