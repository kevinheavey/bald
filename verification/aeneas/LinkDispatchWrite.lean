import LinkDispatchRefines

/-! Check the complete mutation, including the bytes outside the field.
Errors preserve the original buffer and identify the failing check. -/
open Aeneas Aeneas.Std Result
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.concreteInstances false

theorem writer [Direct.Calls] {k : Kind} {i : Direct.ApplyInput} {base off : Std.U64}
    {t : bald_elf_replace_reloc.Target} {n : Std.U32}
    (h : Static k i base off t n) (ordinary : k ≠ .literal)
    (s : Buffer) (loc : Nat) (offset : i.off.val = off.val)
    (small : s.val.length + 8 ≤ Std.Usize.max) :
    match LinkRepair.Mir.run k loc s.val.length base.val off.val (operandValue k t).val i.addend.val with
    | none => Direct.apply false s i = ok
        (.Err (if off.val + k.form.width ≤ s.val.length then .range else .bounds),s)
    | some w => ∃ dst, Direct.apply false s i = ok (.Ok false,dst) ∧
        w.offset = loc + off.val ∧
        dst.val.map UScalar.val = (s.val.take off.val).map UScalar.val ++ w.bytes ++
          (s.val.drop (off.val + w.bytes.length)).map UScalar.val := by
  have spec := Fresh.writer k ordinary loc s i.off base off t i.addend offset small
  rw [apply h ordinary s small,offset]
  unfold transfer at spec
  cases ans : LinkRepair.Mir.run k loc s.val.length base.val off.val
      (operandValue k t).val i.addend.val with
  | none =>
    rw [ans] at spec
    simp [respond,spec,reply]
  | some w =>
    rw [ans] at spec
    obtain ⟨dst,run,pos,bytes⟩ := spec
    exact ⟨dst,by simp [respond,run,reply],pos,bytes⟩

end LinkReference.Dispatch
