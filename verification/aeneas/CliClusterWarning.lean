import CliClusterNames

/-! Repeating a flag does not on its own request a grouping warning.
The first flag matters: an initial -w suppresses the warning even if
a later letter differs. -/
open Aeneas Aeneas.Std Result CliText core.iter.traits.iterator
namespace CliCluster
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1000000

def warning (flags : List Str) (tail : Bool) :=
  match flags with
  | [] => false
  | first :: _ =>
    decide (first ≠ toStr "-w") &&
      (flags.any (fun x => decide (x ≠ first)) || tail && decide (1 < flags.length))

private abbrev test := warn.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool

private theorem differing (s : Slice Str) (f : Str) :
    ∃ i, core.slice.iter.IteratorSliceIter.any test ⟨s,0⟩ f =
      ok (s.val.any (fun x => decide (x ≠ f)),i) := by
  obtain ⟨i,read,_⟩ := (yields s).any test f (fun x => decide (x ≠ f)) (by
    intro x _
    simp [warn.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool.call_mut,
      core.cmp.impls.PartialEqShared.ne, core.str.traits.PartialEqStr.eq])
  exact ⟨i,read⟩

theorem grouped (s : Slice Str) (tail : Bool) :
    warn s tail = ok (warning s.val tail) := by
  simp only [warn, core.slice.Slice.first, bind_ok]
  cases h : s.val with
  | nil => rfl
  | cons f rest =>
    obtain ⟨i,read⟩ := differing s f
    cases tail <;> simp [core.cmp.impls.PartialEqShared.ne, core.str.traits.PartialEqStr.eq,
      core.slice.Slice.iter, read, warning, UScalar.lt_equiv, h]
    all_goals split_ifs <;> simp_all

end CliCluster
