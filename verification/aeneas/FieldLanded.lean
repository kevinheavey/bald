import FieldHome
import FieldPlace
import PeLinkContents

/-! **From the place that Bald gives a section to `Wrote`**, what the claim asks for one part in the file ([PeLinkContents](../PeLinkContents.lean)). -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open PeLink PeLink.Meaning PeLink.Reloc
open LinkBytes (bytes)
namespace FieldLanded
variable {σ : Type} [Foreign σ] [Calls σ]

open PeLink.Link (allows Zeros) in
/-- **What the layout and the other writers owe for one section**, whose part is at `at_` in the claim. `r` is the section of the file there. -/
structure Owed (l : Link) (out : Output) (f n at_ : Nat) (s : Section) (sec : bald_pe_write_plan.OutSec) (off start : Nat) (d : ByteArray) (r : CoreLink.Region) : Prop where
  region : out.mapped.region at_ s.size = some r
  access : allows (l.flags s) r = true
  /-- Bald's record of the output section is what the header says. -/
  address : r.address = sec.rva.val
  offset : r.offset = sec.file_off.val
  place : at_ = sec.rva.val+off
  fits : s.data.size ≤ s.size
  stored : off+s.data.size ≤ r.stored
  /-- No other writer touches it afterwards, but for the checksums of the file. -/
  alone : ∀ j, j < s.data.size → (∀ t ∈ l.finishing f n, j < t.1 ∨ t.1+t.2 ≤ j) → out.bytes.data[start+j]? = d.data[j]?
  zeros : Zeros out.bytes (r.offset+off+s.data.size) (r.offset+min (off+s.size) r.stored)

/-- **A section that Bald writes where `section_job` says is in the file as the claim asks.** -/
theorem landed {l : Link} {out : Output} {f n at_ : Nat} {s : Section} {p object oi si placement} {j : relocations.SectionJob} {data : Slice Std.U8} {rows row} {sec d r}
    (placed : FieldPlace.Placed (σ := σ) p object oi si placement out.bytes.size j) (is : p.outsecs.val[placement.out.val]? = some sec)
    (h1 : bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows) (h2 : Slice.index_usize rows si = ok row)
    (h3 : bald_coff.CoffObject.section_data object row = ok data) (same : bytes data.val = s.data)
    (owed : Owed l out f n at_ s sec placement.off.val j.file.start.val d r) : Landed l out f n at_ s d r := by
  obtain ⟨sec',is',_,start,_⟩ := placed.out
  cases is.symm.trans is'
  obtain ⟨_,_,_,h1',h2',h3',_,stop⟩ := placed.bytes
  cases WriteRun.ok_inj (h1.symm.trans h1')
  cases WriteRun.ok_inj (h2.symm.trans h2')
  cases WriteRun.ok_inj (h3.symm.trans h3')
  have size : s.data.size = data.val.length := by rw [← same,LinkBytes.bytes_size]
  have inside := placed.inside
  have off : at_-r.address = placement.off.val := by rw [owed.place,owed.address]; omega
  have at_file : r.offset+(at_-r.address) = j.file.start.val := by rw [off,owed.offset,start]
  exact {
    region := owed.region
    access := owed.access
    fits := owed.fits
    stored := .inr (by rw [off]; exact owed.stored)
    inside := by rw [at_file,size]; omega
    same := fun k lt out_ => by rw [at_file]; exact owed.alone k lt out_
    zeros := by rw [off]; exact owed.zeros }

#print axioms landed
end FieldLanded
