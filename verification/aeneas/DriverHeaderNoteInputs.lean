import BaldStages
import DriverStripParity
import LinkReferenceTables

/-! Recover the physical input directory before using any facts about the output.
The binner supplies the source of a placement, including a discarded row. -/
namespace DriverHeaderNote
open Aeneas Aeneas.Std BaldStage
open LinkReference LinkReference.Equivalence DriverGnuDomain
open Relr.Elf (number)
open Relr.Elf.Objects (sectionCount)
variable {μ : Type} [bald_output_apply_types.Foreign μ]

/-- The same ld.bfd invocation as the production command projection. -/
theorem options {disk args state} {x : Settings} (domain : Domain disk args)
    (run : (inv.interpret args : CoreLink.Snapshot _).run disk = .ok state)
    (same : SameOptions x state.job) :
    x.finish.buildId = none ∧ x.finish.package = none := by
  obtain ⟨strip,paths,rfl,h⟩ := domain
  rw [DriverStripParity.parsed (disk := disk) (strip := strip) (paths := paths)
    ⟨strip,paths,rfl,h⟩] at run
  change Except.ok (DriverStripParity.state strip paths) = _ at run
  cases run
  rw [same.finish]
  exact ⟨rfl,rfl⟩

attribute [local irreducible] Relr.Elf.number

private theorem ordinary {b names len pos} (slot : smallSection b names len pos = true) :
    number b (pos + 4) 4 ≠ 7 ∧ number b (pos + 4) 4 < 0x70000000 := by
  unfold smallSection at slot
  dsimp only at slot
  have check := (Bool.and_eq_true_iff.mp slot).2
  split at check <;> first | contradiction | omega

set_option maxHeartbeats 1000000 in
/-- GNU direct objects have no SHT_NOTE or processor-specific attribute rows. -/
theorem directory {u : Parsed μ} {b f} (raw : regular b = true) (read : ReadsTables u b f) :
    u.file.sections.val.length ≤ 64 ∧
    ∀ h ∈ u.file.sections.val, h.sh_type.val ≠ 7 ∧ h.sh_type.val < 0x70000000 := by
  have t := LinkObjects.tables read.read
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at raw
  obtain ⟨_,_,few,_,_,_,_,_,_,_,idx,_,_,_,_,rows⟩ := raw
  have nz : number b 60 2 ≠ 0 := by omega
  have size : f.sections.size = number b 60 2 := t.1.trans (by simp [sectionCount,nz])
  refine ⟨by rw [read.sections.length_eq,Array.length_toList,size]; exact few,?_⟩
  intro h mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have lt' : i < f.sections.toList.length := by rwa [← read.sections.length_eq]
  have pair := (List.forall₂_iff_get.mp read.sections).2 i lt lt'
  simp only [List.get_eq_getElem,Array.getElem_toList] at pair
  have inside : i < f.sections.size := by simpa using lt'
  have row := t.2.2.1 i _ (Array.getElem?_eq_getElem inside)
  rw [pair.kind,row.2.2.1,Nat.mul_comm i 64]
  have slot := List.all_eq_true.mp rows i (List.mem_range.mpr (inside.trans_eq size))
  exact ordinary slot

/-- Placement lookup preserves the occurrence and physical header number. -/
def Physical (p : Program μ) (s : Sections) : Prop :=
  ∀ file i row, s.placements file i = some row →
    ∃ u, p.files[file]? = some u ∧ ∃ h, u.file.sections.val[i]? = some h

def DirectReads (p : Program μ) : Prop :=
  ∀ u ∈ p.files, ∃ b f, regular b = true ∧ ReadsTables u b f

theorem small {p : Program μ} {s} (reads : DirectReads p) (placed : Physical p s)
    {file i row} (atRow : s.placements file i = some row) : i < 64 := by
  obtain ⟨u,hit,_,slot⟩ := placed _ _ _ atRow
  obtain ⟨_,_,reg,read⟩ := reads u (List.mem_of_getElem? hit)
  exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp slot).choose (directory reg read).1

#print axioms options
#print axioms directory
#print axioms small
end DriverHeaderNote
