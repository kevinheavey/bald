import DriverLaunchReadyMir
import DriverReadyTail
import CommandDriver

/-! Relate the four normal MIR constructor returns to the ELF catalog's
CommandDriver.world. Only the projection of these particular defaults is
represented. Unit cannot represent later edits to a PE or deferred value. -/
namespace DriverLaunchReady
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverFirstState
open DriverOptionsFinish (PS)
set_option maxRecDepth 6000

private def erase {α : Type} (_ : α) : Unit := ()

/-- Project the four actual constructors before erasure. Missing
or non-boolean field 102 cannot produce the paired observation. -/
def measured : Option (Leaves Unit × DriverPreFinish.Observe Unit) := do
  let bit ← Mir.pe[102]?.join
  let v : Leaves Unit :=
    ⟨erase (Mir.file,Mir.text,Mir.names),erase Mir.pe,erase Mir.enabled,erase Mir.deferred⟩
  return (v,⟨fun _ => bit,fun _ => Mir.deferred.isEmpty⟩)

theorem constructors :
    Mir.file = "" ∧ Mir.text = [] ∧ Mir.names = [] ∧ Mir.enabled = true ∧
    Mir.slot = 102 ∧ Mir.pe[Mir.slot]?.join = some false ∧ Mir.deferred = [] := by
  decide +kernel

/-- Use the existing GNU interface so the next caller needs no cast. -/
abbrev obs := DriverPreFinish.Controls.defaults

theorem observation (v : Leaves Unit) : measured = some (v,obs) := by
  obtain ⟨_,_,_,_,slot,bit,empty⟩ := constructors
  rw [slot] at bit
  rw [measured,bit,empty]
  rcases v with ⟨⟨⟩,⟨⟩,⟨⟩,⟨⟩⟩
  rfl

/-- The constructor measurements, rather than an assumption about
the PE and deferred fields of the final state, supply both bits. -/
theorem bits {v : Leaves Unit} {o : DriverPreFinish.Observe Unit}
    (h : measured = some (v,o)) : DriverReadyTail.Defaults o v := by
  obtain ⟨_,_,_,_,slot,bit,empty⟩ := constructors
  rw [slot] at bit
  rw [measured,bit,empty] at h
  have same := (Prod.mk.inj (Option.some.inj h)).2
  rw [← same]
  exact ⟨rfl,rfl⟩

/-- Recover the foreign replies from the stored result. The projected
bits have meaning only for these defaults and states retaining them. -/
theorem defaults {s : PS Unit}
    (fresh : bald_args.bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s) :
    Returns (leaves s) ∧ measured = some (leaves s,obs) ∧
    DriverReadyTail.Defaults obs (leaves s) :=
  ⟨stored fresh,observation _,bits (observation _)⟩

#print axioms constructors
#print axioms observation
#print axioms bits
#print axioms defaults
end DriverLaunchReady
