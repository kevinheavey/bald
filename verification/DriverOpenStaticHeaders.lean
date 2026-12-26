import ElfFormat
import LinkReferenceHeaders
import RelrParsedDual

/-! The static writer's ELF64 fields, in the vocabulary of HeaderStage.headed.
The section table extent and the load intervals are separate obligations. -/
namespace DriverOpenStatic
open Relr Relr.Elf Relr.Mapping LinkReference

def SectionsFit (b : ByteArray) : Prop :=
  number b 40 8 = 0 ∨
    number b 40 8 + 64 * (if number b 60 2 = 0 then number b (number b 40 8+32) 8 else number b 60 2) ≤ b.size

structure Fields (b : ByteArray) : Prop where
  magic : number b 0 8 % 2^56 = 0x00010102464c457f
  machine : number b 18 2 = 62
  bounded : Stripped.bounded b = true
  sections : SectionsFit b
  static : ∀ h ∈ loads b, h.segment.kind ≠ 2
  extent : ∀ h ∈ loads b, h.segment.kind = 1 →
    h.segment.filesz ≤ h.segment.memsz ∧ h.segment.vaddr + h.segment.memsz ≤ limit ∧
    (h.segment.offset + h.segment.filesz ≤ b.size ∨ (h.segment.filesz = 0 ∧ h.segment.offset < 2^64))
  apart : (loads b).Pairwise fun h k => h.segment.kind = 1 → k.segment.kind = 1 →
    h.segment.vaddr + h.segment.memsz ≤ k.segment.vaddr ∧ SeparateFiles h.segment k.segment

structure Headers (b : ByteArray) : Prop extends Fields b where
  size : b.size ≤ limit

variable {b : ByteArray}

theorem Headers.ident (h : Headers b) :
    (List.range 7).all (fun i => bytes b i == ((Format.ident {})[i]?.getD 0).toNat) = true := by
  have split : number b 0 8 = number b 0 7 + 2^56 * bytes b 7 := by
    simp only [number,Store.read,show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
      show List.range 7 = [0,1,2,3,4,5,6] by decide,List.map_cons,List.map_nil,Nat.zero_add,value]
    omega
  obtain ⟨small,digits⟩ := Metadata.number_octets b 0 7
  have magic := h.magic
  rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by exact small)] at magic
  rw [magic] at digits
  change [127,69,76,70,2,1,1] = [bytes b 0,bytes b 1,bytes b 2,bytes b 3,bytes b 4,bytes b 5,bytes b 6] at digits
  simp only [List.cons.injEq] at digits
  obtain ⟨a,c,d,e,f,g,i,_⟩ := digits
  change (bytes b 0 == 127 && (bytes b 1 == 69 && (bytes b 2 == 76 && (bytes b 3 == 70 &&
    (bytes b 4 == 2 && (bytes b 5 == 1 && (bytes b 6 == 1 && true))))))) = true
  rw [← a,← c,← d,← e,← f,← g,← i]
  rfl

theorem Headers.layout (h : Headers b) : layoutOk (segments b) b.size = true := by
  let rel := fun s t : Segment => t.kind ≠ 1 ∨ s = t ∨
    ((s.vaddr+s.memsz ≤ t.vaddr ∨ t.vaddr+t.memsz ≤ s.vaddr) ∧ SeparateFiles s t)
  have all : ∀ ⦃p⦄, p ∈ loads b → ∀ ⦃q⦄, q ∈ loads b → p.segment.kind = 1 → rel p.segment q.segment := by
    apply List.Pairwise.forall_of_forall_of_flip (l := loads b) (R := fun p q : Program => p.segment.kind = 1 → rel p.segment q.segment)
    · exact fun _ _ _ => .inr (.inl rfl)
    · apply h.apart.imp
      intro p q next a
      by_cases c : q.segment.kind = 1
      · exact .inr (.inr ⟨.inl (next a c).1,(next a c).2⟩)
      · exact .inl c
    · apply h.apart.imp
      intro p q next a
      by_cases c : p.segment.kind = 1
      · exact .inr (.inr ⟨.inr (next c a).1,(next c a).2.swap⟩)
      · exact .inl c
  apply List.all_eq_true.mpr
  intro s mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  by_cases load : p.segment.kind = 1
  · obtain ⟨sz,top,disk⟩ := h.extent p hp load
    refine (Bool.or_eq_true ..).mpr (.inr ((Bool.and_eq_true ..).mpr ⟨decide_eq_true ⟨sz,top,disk,h.size⟩,?_⟩))
    apply List.all_eq_true.mpr
    intro t mt
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mt
    exact decide_eq_true (all hp hq load)
  · simp [load]

theorem Headers.noDynamic (h : Headers b) : (segments b).filter (·.kind == 2) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro s mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  simpa using h.static p hp

end DriverOpenStatic
