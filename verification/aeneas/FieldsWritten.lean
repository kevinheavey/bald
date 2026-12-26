import ApplyRule
import FieldMeans

/-! The fields that Bald writes for the relocations of an x86-64 section are right in the sense of the claim about whole links (`Case.field`), if the instruction stays as it is.
`Apply.written` says which bytes Bald stores, and `FieldMeans.plain` when such bytes are right. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace FieldsWritten
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem little_value : ∀ (w n : Nat), Relr.value ((Apply.little w n).map (·.val)) = n % 2^(8*w)
  | 0, n => by simp [Apply.little,Relr.value,Nat.mod_one]
  | w+1, n => by
    have b : (Apply.byte n).val = n % 256 := BitVec.toNat_ofNat ..
    rw [Apply.little,List.map_cons,Relr.value,little_value w,b,show 8*(w+1) = 8+8*w by omega,Nat.pow_add,Nat.mod_mul]

/-- The file has these bytes at an address. -/
def Stored (c : Case) (a : Nat) (l : List Std.U8) : Prop := ∃ p, c.near a l.length = some p ∧ ∀ i (h : i < l.length), Relr.Elf.bytes c.bytes (p+i) = l[i].val

theorem stored_number {c : Case} {a w n : Nat} (h : Stored c a (Apply.little w n)) : c.number a w = some (n % 2^(8*w)) := by
  obtain ⟨p,near,bytes⟩ := h
  rw [Apply.little_length] at near
  unfold Case.number
  rw [near,Option.map_some,← little_value w n]
  refine congrArg some ?_
  unfold Relr.Elf.number Relr.Store.read
  refine congrArg _ (List.ext_getElem (by simp [Apply.little_length]) fun i low _ => ?_)
  have lt : i < w := by simpa using low
  simp only [List.getElem_map,List.getElem_range]
  exact bytes i (by rw [Apply.little_length]; exact lt)

/-- All rules of x86-64 fill whole fields. -/
theorem whole {n : Nat} {rule : Rule} (known : X86.rule n = some rule) : rule = .whole rule.value rule.width rule.fit ∧ 8*rule.width ≤ 64 := by
  unfold X86.rule at known
  split at known <;> cases known <;> exact ⟨rfl,by decide⟩

/-- **Bald writes a field that the claim accepts**, for a relocation whose instruction stays. `m` has the addresses that Bald looked up (`Apply.Finds`), and they have to
be ones that the claim allows for the symbol (`FieldMeans.Meant`). Nothing else in the section changes. -/
theorem field_written (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (m : SystemLink.Meaning) (base old : Nat) {rule : Rule} (known : X86.rule i.rtype.val = some rule)
    (finds : Apply.Finds s i m i.rtype.val) (place : Apply.At i.place (base+i.off.val))
    (fits : rule.holds (reduce rule.fit (rule.value.compute m i.addend.val (base+i.off.val))) = true) (small : old < 2^(8*rule.width)) (big : Apply.Roomy s)
    (room : i.off.val+rule.width ≤ s.val.length) :
    Apply.Wrote (apply I s i) s i.off.val false (Apply.stored rule m i.addend.val (base+i.off.val) old) ∧
      ∀ (c : Case) (file : Nat) (d : Contribution) (symbol : Nat), let r : Reloc := {offset := i.off.val, code := i.rtype.val, symbol, addend := i.addend.val}
        FieldMeans.Meant c base file d r m rule → Stored c (base+i.off.val) (Apply.stored rule m i.addend.val (base+i.off.val) old) →
        (rule.value = .address ∧ rule.width = 8 ∨ c.file.still (base+i.off.val) rule.width = true) → c.field base file d r rule = some (i.off.val,rule.width) := by
  refine ⟨Apply.written I s i m _ old known finds place fits small big room,?_⟩
  intro c file d symbol r meant there still
  obtain ⟨is,le⟩ := whole known
  refine FieldMeans.plain (r := r) known meant fits ?_ still
  have bytes : Apply.stored rule m i.addend.val (base+i.off.val) old = Apply.little rule.width (CoreLink.Patch.word rule.width (rule.value.compute m i.addend.val (base+i.off.val))) := by
    generalize rule.value = value at *
    generalize rule.width = w at *
    generalize rule.fit = fit at *
    subst is
    exact Apply.stored_whole value w le fit m _ _ old small
  rw [bytes] at there
  rw [stored_number there]
  refine congrArg some (Nat.mod_eq_of_lt ?_)
  unfold CoreLink.Patch.word
  have := Int.emod_lt_of_pos (rule.value.compute m i.addend.val (base+i.off.val)) (b := ((2^(8*rule.width) : Nat) : Int)) (by exact_mod_cast Nat.two_pow_pos _)
  have := Int.emod_nonneg (rule.value.compute m i.addend.val (base+i.off.val)) (b := ((2^(8*rule.width) : Nat) : Int)) (by have := Nat.two_pow_pos (8*rule.width); omega)
  omega

#print axioms field_written
end FieldsWritten
