import LateFill
import ExceptionCases

/-! `late_written` for the five parts in [the cases](ExceptionCases.lean). `#guard` runs Bald's function. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata ExceptionCases
open LateFill
namespace LateExample

#guard LateText == some [(4,1),(6,2),(8,3),(9,3),(12,4),(14,5)]

/-- The code of the plan is in the file, where the layout has it, and the gap in front of it stays. -/
theorem code {v out} (run : loaded = ok (.Ok v,out)) : [out.val[8]?,out.val[9]?,out.val[7]?] = [some 3#u8,some 3#u8,some 0#u8] := by
  obtain ⟨placed,wrote,_,all⟩ := late_written run
  obtain ⟨a,t,x,h,o,made,are,_⟩ := all v rfl layout rfl
  have made : (ok (core.result.Result.Ok late) : Result (core.result.Result _ anyhow.Error)) = ok (.Ok o) := made
  obtain rfl : late = o := core.result.Result.Ok.inj (YieldLoop.same_value made)
  -- The places follow from the layout.
  have where_ : ∀ q ∈ placed, q.1 = 4+q.2.2.1.val := fun q mem => by
    obtain ⟨s,hs,at_⟩ := wrote.at_ q mem
    have own : q.2 ∈ parts layout late := are ▸ List.mem_map_of_mem mem
    have : UScalar.val (ty := .U32) q.2.1 = 0 ∧ q.2.2.1.val ≤ 10 := by
      revert own; generalize q.2 = part; revert part; decide +kernel
    rw [this.1] at hs
    cases Option.some.inj hs
    rw [at_]
    exact Nat.mod_eq_of_lt (by change 4+q.2.2.1.val < 2^64; omega)
  have is : placed = (parts layout late).map fun q => (4+q.2.1.val,q) := by
    rw [← are,List.map_map]
    exact (List.map_id' placed).symm.trans (List.map_congr_left fun q mem => Prod.ext (where_ q mem) rfl)
  subst is
  have apart : Apart ((parts layout late).map fun q => (4+q.2.1.val,q)) := by unfold Apart; decide +kernel
  have text := wrote.stored apart (4+4,(0#u32,4#u64,late.text)) (by decide +kernel)
  have gap := wrote.edited.others 7 (by decide +kernel)
  rw [EditedBytes.at_place,EditedBytes.at_place] at gap
  have gap := Option.map_injective (fun a b same => UScalar.eq_of_val_eq (congrArg (·.toNat) same)) gap
  rw [show out.val[8]? = some 3#u8 from (text 0 (by decide +kernel)).trans (by decide +kernel),show out.val[9]? = some 3#u8 from (text 1 (by decide +kernel)).trans (by decide +kernel),gap]
  decide +kernel

#print axioms code
end LateExample
