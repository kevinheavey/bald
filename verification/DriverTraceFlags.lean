import DriverGnuDomain
import SystemLinkOriginInput
import ShortObjectProofs

/-! Section flags from regular GNU inputs through decoding and selection. -/
namespace LinkReference.Equivalence.DriverTraceFlags
open DriverGnuDomain SystemLink SystemLink.Meaning
open Relr.Elf (number)
open CoreLink (bind_ok)

variable {b : ByteArray} {n : Nat} {d : SystemLink.Contribution}

/-- The complete ELF64 sh_flags word, including the high bytes. -/
def word (b : ByteArray) (n : Nat) := number b (number b 40 8 + 64*n + 8) 8

private theorem allowed {names len pos : Nat} (ok : smallSection b names len pos = true) :
    number b (pos+8) 8 ∈ [0,2,3,6,64] := by
  unfold smallSection at ok
  dsimp only at ok
  have check := (Bool.and_eq_true_iff.mp ok).2
  split at check <;>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil] at check ⊢
  all_goals grind only

private theorem directory (reg : regular b = true) :
    (Short.readSections b).size = number b 60 2 ∧
    ∀ i < number b 60 2, word b i ∈ [0,2,3,6,64] := by
  simp only [regular,Bool.and_eq_true] at reg
  have lt : number b 62 2 < number b 60 2 := of_decide_eq_true reg.1.1.1.1.1.2
  have nz : number b 60 2 ≠ 0 := by omega
  refine ⟨by simp [Short.readSections,← Short.num_eq,nz],?_⟩
  intro i hi
  exact allowed (List.all_eq_true.mp reg.2 i (List.mem_range.mpr hi))

private theorem machine (reg : regular b = true) : Machine.ofFile b = some .x86 := by
  simp only [regular,header,Bool.and_eq_true,beq_iff_eq,and_assoc] at reg
  obtain ⟨_,_,_,_,wide,little,_,_,_,arch,_⟩ := reg
  have fmt : Relr.Elf.Format.of b = {} := by simp [Relr.Elf.Format.of,wide,little]
  have code : Relr.Elf.Format.number {} b 18 2 = 62 := arch
  simp only [Machine.ofFile,fmt,code]
  rfl

/-- The reader can clear SHF_ALLOC on excluded sections. None of the
permitted words changes in that branch. -/
private theorem stored {f : Relr.Elf.Objects.FileInfo} {names s : Relr.Elf.Objects.Section}
    (ok : SystemLink.readSection .x86 b f (relocTables f) names s = .ok d)
    (flags : s.flags ∈ [0,2,3,6,64]) : d.index = s.index ∧ d.flags = s.flags := by
  unfold SystemLink.readSection at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    refine ⟨rfl,?_⟩
    dsimp only
    simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
    rcases flags with h | h | h | h | h <;> rw [h] <;> rfl

set_option maxHeartbeats 1500000 in
theorem decoded {o : ObjectFile} (reg : regular b = true)
    (read : ObjectFile.decode b = .ok o) (slot : o.sections[n]? = some d) :
    d.index = n ∧ d.flags = word b n ∧ d.flags ∈ [0,2,3,6,64] := by
  unfold ObjectFile.decode at read
  rw [machine reg] at read
  dsimp only at read
  obtain ⟨f,info,read⟩ := bind_ok.mp read
  split at read
  case h_2 => cases read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨sections,ss,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  have same : o.sections = sections := by
    split at read
    · obtain ⟨_,_,read⟩ := bind_ok.mp read
      obtain ⟨_,_,read⟩ := bind_ok.mp read
      cases read; rfl
    · obtain ⟨_,_,read⟩ := bind_ok.mp read
      cases read; rfl
  rw [same] at slot
  obtain ⟨s,atRow,parsed⟩ := (mapM_each ss).2 n d slot
  rw [(Short.readInfo_tables info).sections,Array.getElem?_map,Array.getElem?_range] at atRow
  split at atRow
  · rename_i bound
    cases atRow
    have raw : (Short.row b n).flags = word b n := by
      unfold word
      rw [Short.num_eq b 40 8,Nat.mul_comm 64 n]
      rfl
    have flags := (directory reg).2 n (by rwa [← (directory reg).1])
    obtain ⟨idx,eq⟩ := stored parsed (by rw [raw]; exact flags)
    exact ⟨idx,eq.trans raw,by rwa [eq,raw]⟩
  · contradiction

theorem readFlags {path : String} {o : ObjectFile} (reg : regular b = true)
    (read : ObjectFile.read path b = .ok o) (slot : o.sections[n]? = some d) :
    d.index = n ∧ d.flags = word b n ∧ d.tls = false ∧ Case.mergeable d = false := by
  have ok := label_ok read
  cases dec : ObjectFile.decode b with
  | error => rw [dec] at ok; cases ok
  | ok raw =>
    rw [dec] at ok
    cases Except.ok.inj ok
    obtain ⟨idx,eq,flags⟩ := decoded reg dec slot
    refine ⟨idx,eq,?_⟩
    unfold SystemLink.Contribution.tls Case.mergeable
    simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
    rcases flags with h | h | h | h | h <;> rw [h] <;> decide

#print axioms decoded
#print axioms readFlags

end LinkReference.Equivalence.DriverTraceFlags
