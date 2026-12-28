import LinkReferenceStrings
import DriverFreshExits
import DriverUnifiedScope

/-! File-side evidence for the inspected eager-input model. The raw GNU
checks alone allow broken symbol tables and an arbitrary null-row name.
Read the directory including that row before classifying the object. -/
namespace LinkReference.Equivalence.DriverGuardBound
open DriverGnuDomain DriverFreshExits
open Relr.Elf Relr.Elf.Objects
open CoreLink (bind_ok)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

private def spellings : List (List Nat) :=
  ["",".text",".data",".rodata",".bss",".strtab",".shstrtab",".symtab",".rela.text"].map
    CoreLink.letters

private def readNames (b : ByteArray) (f : FileInfo) (strings : Objects.Section) :=
  f.sections.toList.mapM fun s =>
    (nameAt b strings (number b (number b 40 8 + 64*s.index) 4)).toOption

/-- Require a readable ELF directory and the standard empty string at
index zero for null rows. The raw bounds check all other names. -/
def directory (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .error _ => false
  | .ok f =>
    match f.sections[Objects.sectionNames b]? with
    | none => false
    | some t =>
      0 < t.size && bytes b t.start == 0 && f.sections.all fun s =>
        s.kind != 0 || number b (number b 40 8 + 64*s.index) 4 == 0

private theorem firstByte {b : ByteArray} (reg : regular b = true) : bytes b 0 = 127 := by
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at reg
  obtain ⟨size,_,_,elf,_⟩ := reg
  have magic : number b 0 4 = 0x464c457f := eq_of_beq elf
  change bytes b 0 + 256 * Relr.value [bytes b 1,bytes b 2,bytes b 3] = _ at magic
  have room : 0 < b.size := by omega
  rw [bytes,dite_eq_left room] at magic ⊢
  have := UInt8.toNat_lt (b.get 0 room)
  omega

/-- The directory visited by eager has the same row addresses as the raw
bounds. This includes the reader's symbol-independent return arm. -/
private theorem decodedRows {b : ByteArray} {f : FileInfo} (info : readInfoAs 8 1 b = .ok f) :
    f.sections = (Array.range (Objects.sectionCount b)).map
      (fun i => Objects.readSection b 8 i (number b 40 8 + i*64)) := by
  unfold readInfoAs readInfoFor at info
  dsimp only at info
  obtain ⟨_,_,info⟩ := bind_ok.mp info
  obtain ⟨_,_,info⟩ := bind_ok.mp info
  simp only [show (8 == 4) = false from rfl,Bool.false_eq_true,beq_self_eq_true,
    ↓reduceIte,List.toArray_range] at info
  obtain ⟨_,_,info⟩ := bind_ok.mp info
  split at info
  · obtain ⟨_,_,info⟩ := bind_ok.mp info
    cases info
    rfl
  split at info
  case h_2 => cases info
  split at info
  case h_2 => cases info
  obtain ⟨_,_,info⟩ := bind_ok.mp info
  obtain ⟨_,_,info⟩ := bind_ok.mp info
  cases info
  rfl

section
attribute [local irreducible] number bytes

private theorem checkedName {b : ByteArray} {t : Objects.Section} {pos : Nat}
    (fits : t.start + t.size ≤ b.size)
    (nonempty : 0 < t.size) (zero : bytes b t.start = 0)
    (null : number b (pos+4) 4 = 0 → number b pos 4 = 0)
    (small : smallSection b t.start t.size pos = true) :
    ∃ n ∈ spellings, nameAt b t (number b pos 4) = .ok n := by
  have take (s : String) (h : CoreLink.letters s ∈ spellings)
      (test : (number b pos 4 + s.length < t.size &&
        bytes b (t.start + number b pos 4 + s.length) == 0 &&
        s.toList.zipIdx.all fun (c,i) => bytes b (t.start + number b pos 4 + i) == c.toNat) = true) :
      ∃ n ∈ spellings, nameAt b t (number b pos 4) = .ok n := by
    have clean : spellings.all (fun n => !n.contains 0) = true := by decide +kernel
    have nz := List.all_eq_true.mp clean _ h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
    obtain ⟨⟨bound,term⟩,each⟩ := test
    refine ⟨_,h,LinkObjects.string_iff.mpr ⟨fits,?_,?_,?_⟩⟩
    · simp only [CoreLink.letters,List.length_map,String.length_toList]; omega
    · simpa [CoreLink.letters,String.length_toList] using term
    intro i hi
    have lt : i < s.toList.length := by simpa only [CoreLink.letters,List.length_map] using hi
    have mem : (s.toList[i],i) ∈ s.toList.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
    constructor
    · simpa only [CoreLink.letters,List.getElem_map] using
        (eq_of_beq (List.all_eq_true.mp each _ mem)).symm
    · intro bad
      have inside : 0 ∈ CoreLink.letters s := bad ▸ List.getElem_mem hi
      simp [inside] at nz
  simp only [smallSection,Bool.and_eq_true] at small
  replace small := small.2
  split at small <;> try simp only [Bool.and_eq_true,Bool.or_eq_true] at small
  · rw [null (by assumption)]
    exact ⟨[],by decide,LinkObjects.string_iff.mpr
      ⟨fits,by simp [nonempty],by simpa using zero,by simp⟩⟩
  · rcases small with ((h | h) | h)
    · exact take ".text" (by decide) h.2
    · exact take ".data" (by decide) h.2
    · exact take ".rodata" (by decide) h.2
  · exact take ".bss" (by decide) small.2
  · rcases small.2 with h | h
    · exact take ".strtab" (by decide) h
    · exact take ".shstrtab" (by decide) h
  · exact take ".symtab" (by decide) small.1.1.1.1.2
  · exact take ".rela.text" (by decide) small.1.1.1.1.2
  · contradiction

private theorem collect {α : Type} {xs : List α} {g : α → Option (List Nat)}
    (h : ∀ x ∈ xs, ∃ n ∈ spellings, g x = some n) :
    ∃ names, xs.mapM g = some names ∧ names.any gcc = false := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,mem,head⟩ := h _ List.mem_cons_self
    obtain ⟨ns,tail,safe⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have ordinary : spellings.all (fun z => !gcc z) = true := by decide +kernel
    have clean : gcc n = false := by simpa using List.all_eq_true.mp ordinary n mem
    refine ⟨n :: ns,?_,by simp only [List.any_cons,clean,safe,Bool.false_or]⟩
    rw [List.mapM_cons,head,tail]
    rfl

private theorem kindsOf {b : ByteArray} {f : FileInfo} {t : Objects.Section}
    (reg : regular b = true) (info : readInfoAs 8 1 b = .ok f)
    (strings : f.sections[Objects.sectionNames b]? = some t)
    (nonempty : 0 < t.size) (zero : bytes b t.start = 0)
    (null : ∀ s ∈ f.sections, s.kind ≠ 0 ∨ number b (number b 40 8 + 64*s.index) 4 = 0) :
    t.kind = 3 ∧ f.sections.any (·.kind == 0x6fff4c04) = false ∧
      ∃ names, readNames b f t = some names ∧ names.any gcc = false := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at reg
  obtain ⟨_,_,few,_,_,_,_,_,_,_,index,kind,fit,_,_,each⟩ := reg
  have count : number b 60 2 ≠ 0 := by omega
  have simple : number b 62 2 ≠ 0xffff := by omega
  rw [decodedRows info] at strings null ⊢
  simp only [Objects.sectionCount,Objects.sectionNames,beq_iff_eq,count,simple,↓reduceIte,
    Array.getElem?_map,Array.getElem?_range,index,Option.map_some] at strings
  cases strings
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_comm (number b 62 2) 64]
    exact eq_of_beq kind
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨s,mem,h⟩ := Array.any_eq_true'.mp hit
    obtain ⟨i,hi,rfl⟩ := Array.mem_map.mp mem
    have lt := Array.mem_range.mp hi
    simp only [Objects.sectionCount,beq_iff_eq,count,↓reduceIte] at lt
    have check := List.all_eq_true.mp each i (List.mem_range.mpr lt)
    rw [Nat.mul_comm 64 i] at check
    change (number b (number b 40 8 + i*64 + 4) 4 == 0x6fff4c04) = true at h
    simp [smallSection,eq_of_beq h] at check
  · apply collect
    intro sec mem
    have ms := Array.mem_toList_iff.mp mem
    rw [decodedRows info] at ms
    have empty := null sec ms
    obtain ⟨i,hi,rfl⟩ := Array.mem_map.mp ms
    have lt := Array.mem_range.mp hi
    simp only [Objects.sectionCount,beq_iff_eq,count,↓reduceIte] at lt
    have check := List.all_eq_true.mp each i (List.mem_range.mpr lt)
    simp only [Objects.readSection] at empty ⊢
    rw [Nat.mul_comm 64 i] at check empty ⊢
    rw [Nat.mul_comm 64 (number b 62 2)] at fit check
    obtain ⟨n,allowed,read⟩ := checkedName (pos := number b 40 8 + i*64) (t := Objects.readSection b 8 (number b 62 2)
      (number b 40 8 + number b 62 2 * 64)) fit nonempty zero
      (fun h => empty.resolve_left (fun ne => ne h)) check
    exact ⟨_,allowed,congrArg Except.toOption read⟩

theorem plainOf {b : ByteArray} (reg : regular b = true) (ok : directory b = true) :
    DriverFreshExits.plain b := by
  unfold directory at ok
  split at ok
  · contradiction
  rename_i f info
  split at ok
  · contradiction
  rename_i t strings
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Array.all_eq_true',
    Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨kind,deps,names,read,noIR⟩ := kindsOf reg info strings ok.1.1 ok.1.2 ok.2
  have bytes4 : (List.range 4).map (bytes b) = [127,bytes b 1,bytes b 2,bytes b 3] := by
    rw [← firstByte reg]
    rfl
  unfold plain eager
  rw [bytes4,info]
  change (f.sections[Objects.sectionNames b]? >>= _) = _
  rw [strings]
  simp only [Option.bind_eq_bind,Option.bind_some,kind,beq_self_eq_true,guard,ite_true]
  unfold readNames at read
  rw [read]
  simp only [Option.bind_some,noIR,deps]
  rfl

end

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem directories :
    directory DriverPositiveExample.PC.first = true ∧ directory LinkShared.second = true ∧
      directory MissingPair.first = true := by
  rw [← DriverPositiveExample.PC.one_is,← LinkShared.Run.two_is,← MissingPair.one_is]
  -- Rewrite the reader's byte accesses using the checked packed files before
  -- reducing the parser. Keep its matches intact until the kernel checks them.
  delta directory readInfoAs readInfoFor indexedSymbols indexTable indexedSymbol resolveIndex
    directoryEncoding sectionCount sectionNames readSection readSymbol nameAt stringAt number
  simp -iota only [funext DriverPositiveExample.PC.one_bytes, DriverPositiveExample.PC.one_size,
    funext LinkShared.Run.two_bytes, LinkShared.Run.two_size,
    funext MissingPair.one_bytes, MissingPair.one_size]
  rw [DriverPositiveExample.PC.one_is,LinkShared.Run.two_is,MissingPair.one_is]
  decide +kernel

#print axioms plainOf
#print axioms directories
end LinkReference.Equivalence.DriverGuardBound
