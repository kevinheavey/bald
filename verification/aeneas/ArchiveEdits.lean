import ElfReplacePopulation
import Straight

/-! Archive members join and leave a link as edits change what it extracts. The recorded selection follows each new one, and
a weak pointer whose section stays in place is rewritten exactly when its symbol gains or loses a definition. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_population
set_option linter.unusedSimpArgs false

open selection.membership

/-- A member's place in the ledger after a change. -/
def after (old : Bool) : Change → Bool
  | .Add => true
  | .Retire => false
  | .Keep => old

/-- A change is named exactly if there is one, and leads to the new selection. -/
theorem between_exact (old selected : Bool) :
    ∃ c, Change.between old selected = ok c ∧ after old c = selected ∧ (c = .Keep ↔ old = selected) := by
  cases old <;> cases selected <;> exact ⟨_,rfl,rfl,by simp⟩

/-- The address that a repair stores for a new binding. `LinkRepair.Extracted.writer` adds the addend. -/
def rebound (held address : Std.U64) : Option bald_elf_replace_plan.WeakBinding → Std.U64
  | none => held
  | some .Defined => address
  | some .Undefined => 0#u64

/-- The address that a fresh link gives a weak reference. -/
def bound (address : Std.U64) (selected : Bool) : Std.U64 := if selected then address else 0#u64

/-- One edit after another, each comparing the selection with the one before. -/
def edits (address : Std.U64) : Bool → Std.U64 → List Bool → Result Std.U64
  | _,held,[] => ok held
  | old,held,selected :: rest => do
    let change ← weak_change old selected
    edits address selected (rebound held address change) rest

/-- After any number of edits, a weak pointer holds what a fresh link would store, even if the definition is at zero. -/
theorem weak_history (address : Std.U64) (selections : List Bool) : ∀ old,
    edits address old (bound address old) selections = ok (bound address ((old :: selections).getLast (by simp))) := by
  induction selections with
  | nil => intro old; rfl
  | cons selected rest ih =>
    intro old
    have step : ∃ c, weak_change old selected = ok c ∧ rebound (bound address old) address c = bound address selected ∧
        (c = none ↔ old = selected) := by
      cases old <;> cases selected
      · exact ⟨none,by simp [weak_change,Change.between],rfl,by simp⟩
      · exact ⟨some .Defined,by simp [weak_change,Change.between],rfl,by simp⟩
      · exact ⟨some .Undefined,by simp [weak_change,Change.between],rfl,by simp⟩
      · exact ⟨none,by simp [weak_change,Change.between],rfl,by simp⟩
    obtain ⟨c,run,same,_⟩ := step
    rw [edits,run]
    simp only [bind_ok,bind_tc_ok,same]
    rw [ih]
    exact congrArg (fun b => ok (bound address b)) (List.getLast_cons (by simp)).symm

#print axioms between_exact
#print axioms weak_history
end bald_elf_replace_population
