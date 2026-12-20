import CliMultiple
import CliInputs

open Aeneas Aeneas.Std Result bald_args_state.bald_args_common
namespace CliMultiple.Extracted

def applyFlag (lld : Bool) (s : MultipleDefinitions) : Flag → Result MultipleDefinitions
  | .allow => s.set_long_option true
  | .deny => s.set_long_option false
  | .muldefs => s.allow_from_z lld

def encode (lld : Bool) (fs : List Flag) : MultipleDefinitions :=
  if lld && fs.contains .muldefs then .LldMuldefs
  else if fs.getLast?.any (· != .deny) then .Allow else .Reject

theorem step (lld : Bool) (fs : List Flag) (f : Flag) :
    applyFlag lld (encode lld fs) f = ok (encode lld (fs ++ [f])) := by
  cases f <;> cases lld <;>
    cases h : fs.contains .muldefs <;> cases k : fs.getLast?.any (· != .deny) <;>
    simp only [encode, List.contains_append, h, k, List.getLast?_append, List.getLast?_singleton] <;>
    simp [applyFlag, MultipleDefinitions.set_long_option, MultipleDefinitions.allow_from_z,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions.eq, Discriminant.read_discriminant,
      MultipleDefinitions.read_discriminant]

theorem history (lld : Bool) (fs : List Flag) :
    fs.foldlM (applyFlag lld) .Reject = ok (encode lld fs) := by
  induction fs using List.reverseRecOn with
  | nil => cases lld <;> rfl
  | append_singleton fs f ih =>
    rw [List.foldlM_append, ih]
    simp [List.foldlM, step]

theorem decision (lld : Bool) (fs : List Flag) :
    (do let s ← fs.foldlM (applyFlag lld) .Reject
        s.allowed) = ok (allowed lld fs) := by
  rw [history]
  unfold encode allowed
  cases lld && fs.contains .muldefs <;> cases fs.getLast?.any (· != .deny) <;>
    simp [MultipleDefinitions.allowed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions.eq, Discriminant.read_discriminant,
      MultipleDefinitions.read_discriminant]

end CliMultiple.Extracted
