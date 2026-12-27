import DriverGnuDomain
import GroupTables

/-! The raw directory check covers the table cast by the parser. Alignment
repairs preserve the two header fields used here. -/
open Aeneas Aeneas.Std LinkBytes
namespace bald_input_parse.DriverRawGroups
open LinkReference.Equivalence.DriverGnuDomain
open Relr.Elf (number)
open Relr.Elf.Objects (sectionCount)
open bald_elf_abi (Shdr)

variable {b : ByteArray} {d : Slice Std.U8}

theorem allowed {names len p : Nat} (ok : smallSection b names len p = true) :
    number b (p+4) 4 ≠ 17 ∧ number b (p+4) 4 ≠ 18 ∧
      (number b (p+8) 8).testBit 31 = false := by
  unfold smallSection at ok
  dsimp only at ok
  have check := (Bool.and_eq_true_iff.mp ok).2
  have facts : number b (p+4) 4 ≠ 17 ∧ number b (p+4) 4 ≠ 18 ∧
      number b (p+8) 8 ∈ [0,2,3,6,64] := by
    split at check <;>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil] at check ⊢
    all_goals grind only
  refine ⟨facts.1,facts.2.1,?_⟩
  have flags := facts.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
  rcases flags with h | h | h | h | h <;> rw [h] <;> rfl

theorem directory (reg : regular b = true) :
    Plain b ∧ sectionCount b = number b 60 2 ∧ sectionCount b ≤ 64 ∧
    ∀ i < sectionCount b, ∃ names len, smallSection b names len (number b 40 8 + i*64) = true := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at reg
  obtain ⟨_,_,few,head,_,_,_,_,start,_,idx,_,_,_,_,rows⟩ := reg
  simp only [header,Bool.and_eq_true,beq_iff_eq,and_assoc] at head
  obtain ⟨_,wide,little,_,_,_,machine,_⟩ := head
  have nz : number b 60 2 ≠ 0 := by omega
  have count : sectionCount b = number b 60 2 := by simp [sectionCount,nz]
  have byte (p : Nat) : number b p 1 = Relr.Elf.bytes b p := by
    simp [number,Relr.Store.read,Relr.value]
  refine ⟨⟨(byte _).trans wide,(byte _).trans little,machine,by omega,by omega⟩,
    count,by omega,?_⟩
  intro i lt
  rw [Nat.mul_comm i 64]
  exact ⟨_,_,List.all_eq_true.mp rows i (List.mem_range.mpr (by omega))⟩

theorem physical (reg : regular (bytes d.val) = true) {hs} (headers : HeadersOf d hs)
    {i : Nat} {x} (slot : hs.sections.val[i]? = some x) :
    x.sh_type.val ≠ 17 ∧ x.sh_type.val ≠ 18 ∧ x.sh_flags.val.testBit 31 = false := by
  have lt := (List.getElem?_eq_some_iff.mp slot).1
  have fits := headers.sections.fits
  have room : number (bytes d.val) 40 8 + i*64 + 64 ≤ d.val.length := by omega
  have row := headers.sections.row i x slot
  rw [row.kind,row.flags,cell room (by decide),cell room (by decide)]
  obtain ⟨_,_,ok⟩ := (directory reg).2.2.2 i (headers.count ▸ lt)
  exact allowed ok

theorem scanned (reg : regular (bytes d.val) = true) {hs} (headers : HeadersOf d hs)
    {l : List Shdr} {scan}
    (repair : List.Forall₂ (fun x y => y = x ∨ Repaired x y) hs.sections.val l)
    (seen : Seen l l.length scan) :
    (∀ x ∈ l, x.sh_type.val ≠ 17 ∧ x.sh_flags.val.testBit 31 = false) ∧ scan.groups.val = [] := by
  have clear : ∀ x ∈ l, x.sh_type.val ≠ 17 ∧ x.sh_flags.val.testBit 31 = false := by
    intro x mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    have left : i < hs.sections.val.length := by rwa [repair.length_eq]
    obtain ⟨_,kind,flags,_⟩ := same_kind ((List.forall₂_iff_get.mp repair).2 i left lt)
    simp only [List.get_eq_getElem] at kind flags
    rw [kind,flags]
    have ok := physical reg headers (List.getElem?_eq_getElem left)
    exact ⟨ok.1,ok.2.2⟩
  have few := (directory reg).2.2.1
  rw [← headers.count,repair.length_eq] at few
  refine ⟨clear,List.map_eq_nil_iff.mp ((seen.groups (by omega)).trans ?_)⟩
  apply List.filter_eq_nil_iff.mpr
  intro i mem
  have lt := List.mem_range.mp mem
  simp [List.getElem?_eq_getElem lt,(clear _ (List.getElem_mem lt)).1]

#print axioms physical
#print axioms scanned
end bald_input_parse.DriverRawGroups
