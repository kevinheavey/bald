import KindBounds

/-! Slot relocations report either an absolute index, an offset or
no value. All arithmetic is justified by the validated table extent. -/
open Aeneas Aeneas.Std Result kind kind.policy_input OverflowMode
namespace Wasm.Kind

def slot (base count i k : Nat) : Option Nat :=
  if i < count then
    if k = 1 ∨ k = 2 ∨ k = 18 ∨ k = 19 then some (base + i)
    else if k = 12 ∨ k = 24 then some i
    else none
  else none

private theorem liftAdd {x y z : Std.U64} (run : x + y = ok z) :
    x + y = ok z ∧ lift (Std.U64.wrapping_add x y) = ok z :=
  ⟨run,congrArg ok (add64 run).2⟩

private theorem liftSub {x y z : Std.U64} (run : x - y = ok z) :
    x - y = ok z ∧ lift (Std.U64.wrapping_sub x y) = ok z :=
  ⟨run,congrArg ok (sub64 run).2⟩

theorem locations (t : table.Extent) (count : Nat) (i : Std.U64) (k : Std.U8)
    (endAt : t.end.val = t.base.val + count) :
    ∃ v, address t i k = ok (t.base,t.end,v) ∧
      v.map UScalar.val = slot t.base.val count i.val k.val := by
  obtain ⟨n,sub,diff⟩ := returned (Std.U64.sub_spec (x := t.end) (y := t.base) (by omega))
  have len : n.val = count := by omega
  simp only [address,table.Extent.impl.base,table.Extent.minimum,table.Extent.relocation,
    liftSub sub,bind_ok]
  have le : t.end.val ≤ Std.U64.max := by
    clear * - t
    scalar_tac
  by_cases outside : i ≥ n
  · have h : ¬ i.val < count := by
      change n.val ≤ i.val at outside
      omega
    simp only [outside,ite_true,bind_ok,slot,h,ite_false]
    exact ⟨none,rfl,rfl⟩
  have inside : i.val < count := by
    change ¬ n.val ≤ i.val at outside
    omega
  obtain ⟨a,add,sum⟩ := returned (Std.U64.add_spec (x := t.base) (y := i) (by omega))
  simp only [outside,ite_false,slot,inside,ite_true]
  have eq (x : Std.U8) : k = x ↔ k.val = x.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  clear endAt sub diff len le outside inside
  split <;> simp only [liftAdd add,bind_ok,eq,
    show ∀ x : BitVec 8, (x#uscalar : Std.U8).val = x.toNat from fun _ => rfl] at * <;>
    simp_all

theorem tableSlots (base entries : Std.U64) (wide : Bool) (i : Std.U64) (k : Std.U8) :
    let n := base.val + entries.val
    if allowed wide n then
      ∃ t last v, extent base entries wide = ok (.Ok t) ∧
        address t i k = ok (base,last,v) ∧ last.val = n ∧
        v.map UScalar.val = slot base.val entries.val i.val k.val
    else extent base entries wide = ok (.Err (overflow n)) := by
  have h := bounds base entries wide
  dsimp only at h ⊢
  split at h <;> rename_i valid
  · rw [ite_eq_left valid]
    obtain ⟨t,run,b,e⟩ := h
    obtain ⟨v,addr,value⟩ := locations t entries.val i k (by rw [b,e])
    rw [b] at addr value
    exact ⟨t,t.end,v,run,addr,e,value⟩
  · rw [ite_eq_right valid]
    exact h

#print axioms locations
#print axioms tableSlots
end Wasm.Kind
