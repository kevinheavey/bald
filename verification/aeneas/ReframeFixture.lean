import ReframeRoute
import ReframeCases

/-! The original WAS1 two-section oracle, now checked against real
ordered field and body entries over the whole unsigned query domain. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Cutover
open Reframe

def expected (q : Nat) : Option Nat :=
  if q = 1 then some 30
  else if 3 ≤ q ∧ q ≤ 7 then some (q+30)
  else if q = 10 then some 50
  else if q = 26 then some 80
  else if 15 ≤ q ∧ q ≤ 20 then some (q+45)
  else if 25 ≤ q ∧ q ≤ 31 then some (q+51)
  else none

private theorem valid : Ordered fixture.sections.val ∧ Maps fixture ∧ Fits fixture := by
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩ <;>
    simp [Ordered,fixture,alloc.collections.btree.map.Ordered,key,Fits]
  scalar_tac

set_option maxHeartbeats 2000000 in
private theorem image (q : OldOffset) : answer fixture q = expected q.val := by
  by_cases big : 40 ≤ q.val
  · have gap : fixture.sections.val.find? (hit q) = none := by
      simp [fixture,List.find?_eq_none,hit]
      omega
    rw [answer,gap,Option.bind_none,expected]
    split_ifs <;> first | rfl | omega
  · have small : ∀ i : Fin 40, answer fixture (word i.val) = expected i.val := by decide
    let i : Fin 40 := ⟨q.val,by omega⟩
    have eq : word i.val = q := by
      apply UScalar.eq_of_val_eq
      rw [word,Std.U64.ofNatCore,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by unfold i; simp; omega)]
    simpa only [eq] using small i

theorem priority (q : OldOffset) :
    fixture.offset q ⦃ r => r.map UScalar.val = expected q.val ⦄ := by
  rw [← image]
  exact resolve valid.1 valid.2.1 valid.2.2 q

#print axioms priority

end Wasm.Cutover
