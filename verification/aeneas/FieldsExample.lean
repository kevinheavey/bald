import FieldsWritten
import ApplyStatic

/-! A relocation for which the assumptions of `FieldsWritten.field_written` about Bald hold together: `call` at 0x171 in a static program, to 0x160. The word that Bald writes there is
the one at that address in the file of `ContentsExample`, where `call_meant` has the assumptions about the file. -/
-- `fixed` is for both overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace FieldsExample
open SystemLink

instance : Foreign Unit := by constructor <;> exact Unit
instance : ForeignCalls Unit := by constructor <;> (intros; exact fail .panic)

/-- Any value. -/
syntax "fill" : tactic
macro_rules | `(tactic| fill) => `(tactic| repeat' (first | exact () | exact none | exact false | exact [] | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#i64 | exact 0#i32 | exact Slice.from [] (by simp) | exact alloc.vec.Vec.new _ | exact "" | constructor!))

noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Unit) := by fill

/-- What the reference calls the addresses: `f` is at 0x160, also for a call. -/
def there : SystemLink.Meaning := ⟨0x160,0x160,0,fun _ => 0,0,0,0,0⟩

/-- 16 bytes from address 0x170 on. -/
def bytes : Slice Std.U8 := .from (List.replicate 16 0#u8) (by simp; scalar_tac)

/-- The call has its field at offset 1. -/
noncomputable def input : ApplyInput (σ := Unit) := {(by fill : ApplyInput (σ := Unit)) with
  layout := {layout with arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none}, shared_dyn := none, branch_routes := none
  off := 1#usize, rtype := 4#u32, symbol := 0x160#i64, addend := (-4)#i64, place := 0x171#i64, thread_pointer := 0#i64, sym_idx := 0#usize}

theorem fixed : Apply.Fixed input := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [input],⟨_,_,UScalar.cast .U32 0#usize,rfl,?_,rfl⟩⟩
  simp [bald_input_types.SymbolId.from_usize_unchecked,lift,input,massert]

/-- **The assumptions about Bald hold together.** So it writes 0xffffffeb there, the distance from 0x175 to 0x160. -/
theorem call_written : ∃ rule, X86.rule input.rtype.val = some rule ∧ Apply.Finds bytes input there input.rtype.val ∧ Apply.At input.place (0x170+input.off.val) ∧
    rule.holds (reduce rule.fit (rule.value.compute there input.addend.val (0x170+input.off.val))) = true ∧ Apply.Roomy bytes ∧ input.off.val+rule.width ≤ bytes.val.length ∧
    (Apply.stored rule there input.addend.val (0x170+input.off.val) 0).map (·.val) = [0xeb,0xff,0xff,0xff] := by
  refine ⟨.whole .branch 4 .signed,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact Apply.fixed_finds bytes input there fixed (by simp [Apply.At,Apply.Is,input,there]) rfl (by simp [Apply.At,Apply.Is,input,there]) (by decide)
  · simp [Apply.At,Apply.Is,input]
  · simp only [input]; decide +kernel
  · simp only [Apply.Roomy,bytes,Slice.from_val,List.length_replicate]; scalar_tac
  · simp [bytes,input,Rule.whole]
  · simp only [input]; decide +kernel

/-- So **Bald writes the field** that the reference computes. -/
theorem call_field (I : Bool) : ∃ rule, X86.rule input.rtype.val = some rule ∧
    Apply.Wrote (apply I bytes input) bytes input.off.val false (Apply.stored rule there input.addend.val (0x170+input.off.val) 0) := by
  obtain ⟨rule,known,finds,place,fits,big,room,_⟩ := call_written
  exact ⟨rule,known,(FieldsWritten.field_written I bytes input there 0x170 0 known finds place fits (by positivity) big room).1⟩

#print axioms call_written
#print axioms call_field
end FieldsExample
