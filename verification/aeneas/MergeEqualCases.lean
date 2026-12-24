import LayoutBinMergeEqual

/-! Four sections of two kinds. -/
open Aeneas Aeneas.Std Result bald_layout_bin_merge_equal
namespace MergeEqualCases

def kinds : List Nat := [5,6,5,6]

/-- Remembers the kind of each section that is new. -/
def listed : SeenSections (List (Nat × bald_layout_bin_merge_core.MergeInputId × UniqueScanId)) := ⟨fun seen input fresh => do
  let i ← bald_layout_bin_merge_core.MergeInputId.index input
  let kind := kinds[i.val]?.getD 0
  match seen.find? (·.1 == kind) with
  | some e => ok (e.2,seen)
  | none => ok ((input,fresh),(kind,input,fresh) :: seen)⟩

def EqualGroups : Option (List Nat × List Nat × List Nat) :=
  let ids (l : List bald_layout_bin_merge_core.MergeInputId) : Result (List Nat) :=
    l.mapM fun id => do let i ← bald_layout_bin_merge_core.MergeInputId.index id; ok (UScalar.val i)
  match (do
    let (r,_) ← group_equal listed 4#usize []
    let reps ← ids r.representatives.val
    let unique ← ids r.unique.val
    ok (reps,r.scans.val.map fun x : Std.U32 => x.val,unique)).match with
  | .ok x => some x
  | _ => none

end MergeEqualCases
