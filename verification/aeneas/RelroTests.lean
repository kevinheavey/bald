import LoadBody

/-! The shipped tests of which sections RELRO protects always return, and a lazy GOT with a header has bytes in the file.
So `LoadBody` covers the tests that the default layout uses. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open SectionStep LoadPlace LoadBody
namespace RelroTests
-- One tactic goes through functions of different shapes, and the two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The call returns, and its result has the property. -/
def Gives {α : Type} (P : α → Prop) (m : Result α) : Prop := ∃ x, m = ok x ∧ P x

abbrev Returns {α : Type} (m : Result α) : Prop := Gives (fun _ => True) m

theorem Gives.next {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β} (h : Returns m) (k : ∀ x, Gives P (f x)) :
    Gives P (m >>= f) := by
  obtain ⟨x,run,-⟩ := h
  obtain ⟨y,more,p⟩ := k x
  exact ⟨y,(Straight.pass run f).trans more,p⟩

theorem Gives.either {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : Result α} (yes : c → Gives P x)
    (no : ¬c → Gives P y) : Gives P (if c then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- Comparing a name with a word of the same length. -/
theorem Gives.word {α : Type} {P : α → Prop} {k : Std.Usize} {n : Slice Std.U8} (x : Array Std.U8 k) (m : Std.Usize)
    (f : Std.I32 → Result α) (a : Slice.len n = m) (b : k.val = m.val) (rest : ∀ i, Gives P (f i)) :
    Gives P (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch n s m; f i) := by
  have a' : n.length = m.val := by rw [← a]; simp
  obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec n (Array.to_slice x) m (by omega) (by simp [b]))
  rw [lift,bind_ok,run,bind_ok]
  exact rest i

theorem writeBit : Returns bald_elf_types.SHF_WRITE := by
  unfold bald_elf_types.SHF_WRITE; exact ⟨_,Straight.shl _ _ (by decide),trivial⟩
theorem codeBit : Returns bald_elf_types.SHF_EXECINSTR := by
  unfold bald_elf_types.SHF_EXECINSTR; exact ⟨_,Straight.shl _ _ (by decide),trivial⟩
theorem threadBit : Returns bald_elf_types.SHF_TLS := ⟨_,tlsBit,trivial⟩

/-- Every branch of a test that compares names and bits. -/
macro "returns" : tactic => `(tactic| repeat' first
  | exact ⟨_,rfl,trivial⟩
  | exact writeBit
  | exact codeBit
  | exact threadBit
  | refine .either (fun _ => ?_) (fun _ => ?_)
  | refine .word _ _ _ (by assumption) rfl (fun _ => ?_)
  | refine .next ?_ (fun _ => ?_)
  | split)

theorem lazy_slots (i : bald_output_section_bits.HostedInputs) : Returns (bald_output_section_bits.HostedInputs.lazy_binding_slots i) := by
  unfold bald_output_section_bits.HostedInputs.lazy_binding_slots; returns

theorem stays (s : Section) (now : Bool) : Returns (relro.stays_after_startup s now) := by
  have nobits : Returns (bald_layout_merge_types.OutputSection.is_nobits s) := ⟨_,rfl,trivial⟩
  have lazy_ := lazy_slots s.inputs
  unfold relro.stays_after_startup
  repeat' first
    | exact nobits
    | exact lazy_
    | returns

theorem named (n : Slice Std.U8) (flags : Std.U64) (now : Bool) : Returns (relro.is_relro n flags now) := by
  unfold relro.is_relro; returns

theorem in_relro (s : Section) (now lld : Bool) : Returns (relro.in_relro_for s now lld) := by
  have one := stays s now
  have two := named s.name s.flags now
  have three : Returns (relro.toc s.name) := by unfold relro.toc; returns
  have four : Returns (relro.protected_by_type s.sh_type) := by unfold relro.protected_by_type; returns
  have five (b : Bool) : Returns (relro.late s.name b) := by unfold relro.late; returns
  have six : Returns (relro.eh_frame s.name) := by unfold relro.eh_frame; returns
  have seven (a b : Bool) : Returns (relro.gnu_only s.name a b) := by unfold relro.gnu_only; returns
  have eight := lazy_slots s.inputs
  unfold relro.in_relro_for
  repeat' first
    | exact one
    | exact two
    | exact three
    | exact four
    | exact five _
    | exact six
    | exact seven _ _
    | exact eight
    | returns

theorem script (s : Section) : Returns (bald_layout_merge_types.OutputSection.script_index s) := by
  obtain ⟨h,isH,-⟩ : Returns bald_layout_merge_types.SectionOrigin.HOST := by
    unfold bald_layout_merge_types.SectionOrigin.HOST
    exact ⟨_,Straight.shl _ _ (by decide),trivial⟩
  unfold bald_layout_merge_types.OutputSection.script_index bald_layout_merge_types.OutputSection.script_id
  cases s.script_command with
  | none => exact ⟨none,by simp [core.option.Option.filter,core.option.Option.map],trivial⟩
  | some c =>
    have pos : c.inner.val.val ≠ 0 := c.inner.property
    obtain ⟨d,sub1,sub2,_⟩ := Straight.minus32 c.inner.val 1#u32 (by simp; omega)
    simp only [core.option.Option.filter,
      bald_layout_merge_types.OutputSection.script_id.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SectionOriginBool.call_once,
      core.num.nonzero.NonZero.get,isH,lift,bind_ok]
    by_cases b : c.inner.val &&& h = 0#u32
    · exact ⟨_,by simp [b,core.option.Option.map,
        bald_layout_merge_types.OutputSection.script_id.closure_1.Insts.CoreOpsFunctionFnOnceTupleSectionOriginScriptCommandId.call_once,
        bald_layout_merge_types.OutputSection.script_index.closure.Insts.CoreOpsFunctionFnOnceTupleScriptCommandIdUsize.call_once,
        core.num.nonzero.NonZero.get,sub1,sub2,lift]; rfl,trivial⟩
    · exact ⟨none,by simp [b,core.option.Option.map],trivial⟩

theorem header (s : Section) : Gives (fun b => b = true → zero s = false) (relro.has_lazy_header s) := by
  have one := script s
  have two := lazy_slots s.inputs
  unfold relro.has_lazy_header
  repeat' first
    | exact ⟨_,rfl,by simp [zero,bald_elf_types.SHT_NOBITS]⟩
    | exact one
    | exact two
    | refine .word _ _ _ (by assumption) rfl (fun _ => ?_)
    | refine .either (fun _ => ?_) (fun _ => ?_)
    | refine .next ?_ (fun _ => ?_)
    | split

/-- The tests of the default layout, as `LoadBody` needs them. -/
theorem tests (now : Bool) : ∃ T, Tests plain.layout_with_headers.closure.Insts.CoreOpsFunctionFnTupleShared7OutputSectionTraits now T ∧
    ∀ s, relro.in_relro_for s now false = ok (T s).relro ∧ relro.has_lazy_header s = ok (T s).lazy := by
  choose r hr using fun s => in_relro s now false
  choose l hl using header
  refine ⟨fun s => ⟨r s,l s⟩,fun s => ⟨?_,(hl s).2⟩,fun s => ⟨(hr s).1,(hl s).1⟩⟩
  show plain.layout_with_headers.closure.Insts.CoreOpsFunctionFnTupleShared7OutputSectionTraits.call now s = _
  unfold plain.layout_with_headers.closure.Insts.CoreOpsFunctionFnTupleShared7OutputSectionTraits.call
  exact (Straight.pass (hr s).1 _).trans ((Straight.pass (hl s).1 _).trans rfl)

#print axioms tests
end RelroTests
