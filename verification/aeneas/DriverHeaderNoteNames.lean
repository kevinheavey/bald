import DriverHeaderNoteInputs
import DriverDomainNames
import Batteries.Tactic.OpenPrivate

/-! bald-layout-bin-names skips SHT_NULL and tests names, not section
types, for properties and attributes. Apply the domain's byte-level
spelling lemma at the original occurrence, even without a system link. -/
namespace DriverHeaderNote
open LinkReference.Equivalence DriverGnuDomain BaldStage SystemLink CoreLink
open Relr.Elf (number)
open Relr.Elf.Objects (sectionCount)
open private LinkReference.Equivalence.DriverDomainNames.row from DriverDomainNames
attribute [local irreducible] Relr.Elf.number Short.text

variable {μ : Type} [bald_output_apply_types.Foreign μ]

def Named (p : BaldStage.Program μ) (title : String) : Prop :=
  ∃ u ∈ p.files, ∃ i h, u.file.sections.val[i]? = some h ∧ h.sh_type.val ≠ 0 ∧
    let b := bytesOf u.file.data
    let base := number b 40 8
    let names := number b (base + 64 * number b 62 2 + 24) 8
    letters title = Short.text b (names + number b (base + 64*i) 4)

set_option maxHeartbeats 1000000 in
theorem permitted {p : BaldStage.Program μ} (reads : DirectReads p)
    {title} (named : Named p title) : title ∈ DriverDomainNames.permitted := by
  obtain ⟨u,mem,i,h,hit,nonzero,label⟩ := named
  obtain ⟨b,f,raw,read⟩ := reads u mem
  dsimp only at label
  rw [read.bytes] at label
  have t := LinkObjects.tables read.read
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at raw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,idx,_,_,_,_,rows⟩ := raw
  have nz : number b 60 2 ≠ 0 := by omega
  have size : f.sections.size = number b 60 2 := t.1.trans (by simp [sectionCount,nz])
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have lt' : i < f.sections.toList.length := by rwa [← read.sections.length_eq]
  have pair := (List.forall₂_iff_get.mp read.sections).2 i lt lt'
  simp only [List.get_eq_getElem,Array.getElem_toList] at pair
  have inside : i < f.sections.size := by simpa using lt'
  have hdr := t.2.2.1 i _ (Array.getElem?_eq_getElem inside)
  rw [pair.kind,hdr.2.2.1,Nat.mul_comm i 64] at nonzero
  have slot := List.all_eq_true.mp rows i (List.mem_range.mpr (inside.trans_eq size))
  exact (LinkReference.Equivalence.DriverDomainNames.row slot label).resolve_left (fun e => nonzero e.1)

#print axioms permitted
end DriverHeaderNote
