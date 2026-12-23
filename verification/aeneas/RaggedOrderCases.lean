import RaggedTable

/-! Order a short and a long list of positions in a table with rows of two, none and two. -/
open Aeneas Aeneas.Std Result bald_ragged_table
namespace RaggedOrderCases

def ordered (marks : List Bool) (positions : List (Std.Usize × Std.Usize)) (h : marks.length < 100) (k : positions.length < 100) :
    List (Nat × Nat) :=
  let set : RaggedSet := ⟨⟨.from [0#usize,2#usize,2#usize,4#usize] (by simp; scalar_tac),.from marks (by scalar_tac)⟩,
    .from positions (by scalar_tac)⟩
  match (RaggedSet.into_sorted_positions set).match with
  | .ok v => v.val.map fun p => (p.1.val,p.2.val)
  | _ => []

def RaggedSparse := ordered [true,false,true,false] [(2#usize,0#usize),(0#usize,0#usize)] (by decide) (by decide)
def RaggedDense := ordered [true,true,true,true]
  [(2#usize,1#usize),(0#usize,0#usize),(2#usize,0#usize),(0#usize,1#usize)] (by decide) (by decide)

end RaggedOrderCases
