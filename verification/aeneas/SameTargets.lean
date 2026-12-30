import TargetTable

/-! Two resolutions in which every global has the same section give the same edges. So the driver can mark before it has
bound all names, if what it binds later changes no section. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open TargetTable
namespace SameTargets
variable {σ : Type} [Foreign σ] [Calls σ] {D E : Type}

/-- Both resolutions give each symbol of the file the same global, and each global the same section. -/
structure Agree (find : targets.Definitions D) (d : D) (hint : Slice Std.U32) (find' : targets.Definitions E) (e : E) (hint' : Slice Std.U32)
    (files : Slice bald_input_types.ObjectFile) (file : bald_input_types.FileId) : Prop where
  slots : ∀ i o o', find.slot d file i = ok o → find'.slot e file i = ok o' → o = o'
  sections : ∀ g x x' o o', find.definition d g = ok x → find'.definition e g = ok x' → targets.defined_in files x hint g = ok o →
    targets.defined_in files x' hint' g = ok o' → o = o'

omit [Calls σ] in
private theorem same_word {find : targets.Definitions D} {d : D} {hint : Slice Std.U32} {find' : targets.Definitions E} {e : E}
    {hint' : Slice Std.U32} {files : Slice bald_input_types.ObjectFile} {file : bald_input_types.FileId}
    (agree : Agree find d hint find' e hint' files file) (g : Std.Usize) {w w' : GcTarget}
    (a : word find files d hint g = ok w) (b : word find' files e hint' g = ok w') : w = w' := by
  unfold word at a b
  obtain ⟨x,def_,a⟩ := ScanFrames.split a
  obtain ⟨o,sect,a⟩ := ScanFrames.split a
  obtain ⟨x',def',b⟩ := ScanFrames.split b
  obtain ⟨o',sect',b⟩ := ScanFrames.split b
  obtain rfl := agree.sections g x x' o o' def_ def' sect sect'
  exact ok_injective (a.symm.trans b)

omit [Calls σ] in
private theorem same_slot {find : targets.Definitions D} {d : D} {hint : Slice Std.U32} {find' : targets.Definitions E} {e : E}
    {hint' : Slice Std.U32} {files : Slice bald_input_types.ObjectFile} {file : bald_input_types.FileId}
    (agree : Agree find d hint find' e hint' files file) (symbols : Nat) (n : Option Nat) {s s' : Std.Usize}
    (a : Slot find d file symbols n s) (b : Slot find' e file symbols n s') : s = s' := by
  cases n with
  | none => exact Eq.trans a b.symm
  | some n =>
    simp only [Slot] at a b
    split at a
    · rename_i inside
      rw [ite_eq_left inside] at b
      obtain ⟨i,o,at_,run,rfl⟩ := a
      obtain ⟨j,o',at',run',rfl⟩ := b
      obtain rfl : i = j := UScalar.eq_of_val_eq (at_.trans at'.symm)
      rw [agree.slots i o o' run run']
    · rename_i outside
      rw [ite_eq_right outside] at b
      exact a.trans b.symm

/-- The tables of targets are the same, so the drain follows the same edges. -/
theorem tables_agree {find : targets.Definitions D} {d : D} {hint : Slice Std.U32} {find' : targets.Definitions E} {e : E}
    {hint' : Slice Std.U32} {files : Slice bald_input_types.ObjectFile} {file : bald_input_types.FileId}
    (agree : Agree find d hint find' e hint' files file) (words : Slice Std.U64) (small : 64 * words.val.length ≤ Std.Usize.max)
    {cache cache' : targets.TargetCache} (honest : Honest find files d hint cache) (honest' : Honest find' files e hint' cache')
    {empty out out' : Slice GcTarget} (run : targets.file_targets find files file words d hint cache empty = ok out)
    (run' : targets.file_targets find' files file words e hint' cache' empty = ok out') : out = out' := by
  obtain ⟨obj,here,length,rows⟩ := targets_exact find files d hint file words cache honest small run
  obtain ⟨obj',here',length',rows'⟩ := targets_exact find' files e hint' file words cache' honest' small run'
  obtain rfl := Option.some.inj (here.symm.trans here')
  refine (Slice.eq_iff _ _).mpr (List.ext_getElem? fun k => ?_)
  by_cases inside : k < empty.val.length
  · obtain ⟨s,slot,row⟩ := rows k inside
    obtain ⟨s',slot',row'⟩ := rows' k inside
    obtain rfl := same_slot agree _ _ slot slot'
    split at row
    · rename_i none_
      rw [ite_eq_left none_] at row'
      exact row.trans row'.symm
    · rename_i some_
      rw [ite_eq_right some_] at row'
      obtain ⟨w,eq,is⟩ := row
      obtain ⟨w',eq',is'⟩ := row'
      exact eq.trans ((congrArg some (same_word agree s is is')).trans eq'.symm)
  · exact (List.getElem?_eq_none (by omega)).trans (List.getElem?_eq_none (by omega)).symm

#print axioms tables_agree
end SameTargets
