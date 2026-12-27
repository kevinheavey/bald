import DriverFinishInvoke
import DriverFinishInvokeControls

/-! The effect premises themselves hold for the same fixture as the
executable controls. The negative cases fail already at check, before
any universally quantified continuation can be used. -/
namespace LinkReference.Equivalence.DriverFinishInvoke.Witness
open Aeneas Aeneas.Std Result bald_args DriverFinishParse Settle
open private LinkReference.Equivalence.DriverFinishParse.Controls.calls from DriverFinishParseControls
open private DriverPreFinish.Controls.pair from DriverPreFinishControls

private abbrev fixture := LinkReference.Equivalence.DriverFinishParse.Controls.calls
private abbrev context : Steps Nat Bool String := ⟨7,.Gnu,true,some none⟩

private def plain (s : State Unit) : Bool :=
  s.elf_dynamic.version_text.val.isEmpty && !s.elf_link.default_symver &&
  (s.elf_layout.build_id matches .Disabled) && (s.common.icf matches .Mode .None)

private def live (strip : Bool) : Bool :=
  match DriverPreFinish.Controls.pair strip with
  | none => false
  | some s => DriverPreFinish.Controls.eligible s && plain s

#guard live false
#guard live true

theorem effects (s : State Unit) (h : plain s) :
    Calls (fixture false) s context (names s) s.input := by
  simp only [plain,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨empty,off⟩,_⟩,_⟩ := h
  refine ⟨context,none,context,⟨none,none⟩,context,rfl,rfl,?_,?_⟩
  · let pos : bald_args_common.NamedFilePosition := ⟨0#usize,false,false,false,false,false⟩
    let p := pages s s.elf_dynamic.cli_script_order s.elf_link.ignored_z s.script.warnings
      s.optimization.args.memtag pos
    have fmt : (bundle p).elf_dynamic.version_text.val.isEmpty = true := by
      unfold bundle
      split <;> exact empty
    have sym : (bundle p).elf_link.default_symver = false := by
      unfold bundle
      split <;> exact off
    refine ⟨context,context,_,context,_,_,_,pos,context,rfl,rfl,rfl,rfl,
      context,context,bundle p,context,context,context,rfl,rfl,?_,rfl,?_,?_⟩
    · change Versions _ (bundle p) _ _ _
      simp [Versions,fmt,Defaults,sym]
    · unfold bundle
      split <;> rfl
    · unfold bundle
      split <;> rfl
  · intro id t _
    refine ⟨fun _ _ _ => ⟨_,_,rfl⟩,?_⟩
    intro u r _ dyn _
    refine ⟨r,u.pe,rfl,?_⟩
    intro elf errors _ _
    exact ⟨r,rfl,fun _ => ⟨none,r,rfl⟩⟩

/-- The callback witness lives on the producer's joint domain, including
the ICF and build-style checks. Both guards above exercise these premises. -/
theorem joint {s : State Unit} (ok : DriverPreFinish.Controls.eligible s) (h : plain s) :
    DriverPreFinish.Direct DriverPreFinish.Controls.defaults s ∧
    CommandEnd.Ready s (BaldStageCommand.parts s) ∧
    s.common.icf ≠ .SafeThunks ∧ (∀ e, s.elf_layout.build_id ≠ .Invalid e) ∧
    Calls (fixture false) s context (names s) s.input := by
  obtain ⟨d,ready⟩ := DriverPreFinish.Controls.joint ok
  refine ⟨d,ready,?_,?_,effects s h⟩
  · intro bad
    simp [plain,bad] at h
  · intro e bad
    simp [plain,bad] at h

theorem rejected (s : State Unit) (o inputs) :
    ¬ Calls (fixture true) s context o inputs := by
  rintro ⟨_,_,_,_,_,h,_⟩
  simp [fixture,LinkReference.Equivalence.DriverFinishParse.Controls.calls,context] at h

theorem changedDriver (s : State Unit) (o inputs) :
    ¬ Calls (fixture false) s {context with driver := .Ld} o inputs := by
  rintro ⟨_,_,_,_,_,h,_⟩
  simp [fixture,LinkReference.Equivalence.DriverFinishParse.Controls.calls] at h

#print axioms effects
#print axioms joint
#print axioms rejected
#print axioms changedDriver
end LinkReference.Equivalence.DriverFinishInvoke.Witness
