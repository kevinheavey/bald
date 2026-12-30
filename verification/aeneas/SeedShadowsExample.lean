import SeedShadows
import SeedShadowsCases
import Evaluate

/-! The table of five files that all define one name: a library, two objects, and a library that comes with `--as-needed` twice. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_seeds
open bald_resolve_extract_seeds.bald_resolve_extract_seed_inputs (FileSeed)
namespace SeedShadowsCases
open SeedShadows

def five : Slice (FileSeed (σ := Unit)) := list [seed true [named 4#usize] [],seed false [named 4#usize] [],seed false [named 4#usize] [],
  seed true [] [(named 4#usize,false)],seed true [] [(named 4#usize,false)]]
theorem key_ : (named 4#usize).ordinal.key = ok 1#usize := by
  obtain ⟨k,run,is⟩ := key_exact (named 4#usize)
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq is))
run_def table_ : shadows.dso_shadows (σ := Unit) input same () () files five (⟨0#usize,0#usize⟩,list []) () using key_

/-- **The library comes first, an object after it, and both other libraries can be left out.** -/
theorem one_name : (held table_.first 1#usize).map (·.val) = some 0 ∧ (held table_.regular 1#usize).map (·.val) = some 1 ∧
    (libs table_.needed 1#usize).map (·.val) = [3,4] := by
  obtain ⟨table,_⟩ := shadows_exact input same () () files five ⟨0#usize,0#usize⟩ (list []) () (fun _ _ => rfl) rfl rfl (by decide) table__run
  exact ⟨(table.first _).trans (by decide),(table.regular _).trans (by decide),(table.needed _).trans (by decide)⟩

#print axioms one_name
end SeedShadowsCases
