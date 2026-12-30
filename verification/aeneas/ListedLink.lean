import ListedRows
import ScanWitness
import EvaluateSorts

/-! The link of `ScanWitness`, with the lists of its members. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_extract_walks
namespace ScanWitness
open ListedRows (listed)

/-- One chunk with the lists of the inputs 1 and 2. Input 0 is a named file, and has none. -/
def lists_ : lists.MemberLists := ⟨vec [⟨vec [(nameRef 8#usize,.Real),(nameRef 4#usize,.Real)],vec [],vec [none,some (⟨0#usize,1#usize⟩,⟨0#usize,0#usize⟩),some (⟨1#usize,2#usize⟩,⟨0#usize,0#usize⟩)]⟩]⟩
run_def first_list : lists.MemberLists.member lists_ 1#usize
run_def second_list : lists.MemberLists.member lists_ 2#usize

/-- What `scan_loads` assumes holds for this link with its lists. -/
theorem with_lists {used : LinkResolve.Object → Prop} : ScanReplay.Inputs (σ := Unit) members (some lists_) () raise archives [] [user] [user] units place used :=
  listed inputs fun i o row l member call list => by
    rcases rows_ call with ⟨e,rfl⟩ | ⟨e,rfl⟩
    · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq e
      cases AppendRows.ok_inj (list.symm.trans first_list_run)
      exact ⟨rfl,rfl⟩
    · obtain rfl : i = 2#usize := UScalar.eq_of_val_eq e
      cases AppendRows.ok_inj (list.symm.trans second_list_run)
      exact ⟨rfl,rfl⟩

#print axioms with_lists
end ScanWitness
