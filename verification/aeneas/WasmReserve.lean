import OverflowMode
import Extent
import WasmArithmetic

/-! A placement consumes the gap and the segment together. No failure
changes either cursor, even when the shift or the rounded address
itself is out of range. -/
open Aeneas Aeneas.Std Result extent
open OverflowMode
namespace Wasm.Room

def Reservation (d : DataExtent) (k size : Nat) (r : Option Std.U64 × DataExtent) : Prop :=
  let base := aligned d.occupied.val k
  let next := base + size
  if k < 64 ∧ next ≤ d.reserved.val then
    ∃ address, r.1 = some address ∧ address.val = base ∧
      r.2.occupied.val = next ∧ r.2.occupied.val ≤ d.reserved.val ∧ r.2.reserved = d.reserved
  else r = (none,d)

theorem reserve (d : DataExtent) (p : Std.U32) (size : Std.U64) :
    DataExtent.reserve_aligned d p size ⦃ r => Reservation d p.val size.val r ⦄ := by
  rcases shifted p with ⟨e,tooBig⟩ | ⟨a,e,power,width⟩
  · simp only [DataExtent.reserve_aligned,e,lift,bind_ok,core.option.Try.branch,
      core.option.FromResidual.from_residual,WP.spec_ok,Reservation,not_lt.mpr tooBig,
      false_and,ite_false]
  obtain ⟨mask,sub,branches⟩ := alignment d.occupied a p.val power width
  simp only [DataExtent.reserve_aligned,e,lift,bind_ok,core.option.Try.branch,sub64 sub]
  have bound : d.reserved.val < 2^64 := d.reserved.bv.isLt
  rcases branches with ⟨miss,over⟩ | ⟨z,hit,eq⟩
  · have bad : ¬ aligned d.occupied.val p.val + size.val ≤ d.reserved.val := by omega
    simp only [miss,bind_ok,core.option.FromResidual.from_residual,WP.spec_ok,Reservation,
      bad,and_false,ite_false]
  simp only [hit,bind_ok]
  rcases difference d.reserved (z &&& ~~~mask) with ⟨small,lt⟩ | ⟨space,avail,amount⟩
  · have bad : ¬ aligned d.occupied.val p.val + size.val ≤ d.reserved.val := by omega
    simp only [small,bind_ok,core.option.FromResidual.from_residual,WP.spec_ok,Reservation,
      bad,and_false,ite_false]
  simp only [avail,bind_ok]
  by_cases more : size > space
  · have bad : ¬ aligned d.occupied.val p.val + size.val ≤ d.reserved.val := by scalar_tac
    simp only [more,ite_true,WP.spec_ok,Reservation,bad,and_false,ite_false]
  have fits : aligned d.occupied.val p.val + size.val ≤ d.reserved.val := by scalar_tac
  simp only [ite_eq_right more]
  obtain ⟨last,add,plus⟩ := result (Std.U64.add_spec (x := z &&& ~~~mask) (y := size) (by scalar_tac))
  simp only [add64 add]
  simp [Reservation,width,fits,plus,eq]

#print axioms reserve
end Wasm.Room
