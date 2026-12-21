import UnresolvedActions

/-! Already queued errors consume the budget. One extra element
signals truncation. A call to the warning sink leaves the queue alone,
including when a quiet sink discards the notification. -/
open Aeneas Aeneas.Std Result unresolved alloc.vec
namespace Wasm.Undefined

def room (n b : Nat) : Bool := b == 0 || decide (n ≤ b)

def record (a : Action) (f q : Bool) (n b : Nat) := severe f q a && room n b

theorem budget (b : Std.Usize) (s : Str) (xs : Errors) :
    escalate b s xs = if room xs.val.length b.val then
        (do
          let ys ← xs.push (report s)
          ok (ys,none))
      else ok (xs,none) := by
  have z : b = 0#usize ↔ b.val = 0 :=
    ⟨by rintro rfl; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have n : xs.len ≤ b ↔ xs.val.length ≤ b.val := Iff.rfl
  simp only [escalate,z,n,room,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,ite_or]

theorem distinct (a : Action) (f q : Bool) :
    severe f q a = true → notify f q a = false := by
  cases a <;> cases f <;> cases q <;> decide

theorem delivery (p : Policy) (b : Std.Usize) (f q : Bool) (s : Str) (xs : Errors)
    (space : record p.action f q xs.val.length b.val → xs.val.length < Std.Usize.max) :
    ∃ ys w, route p b f q s xs = ok (ys,w) ∧
      ys.val = xs.val ++ (if record p.action f q xs.val.length b.val then [report s] else []) ∧
      w = if notify f q p.action then some (report s) else none := by
  rw [promote]
  cases err : severe f q p.action with
  | false =>
    simp [record,err]
  | true =>
    have silent := distinct _ _ _ err
    cases h : room xs.val.length b.val with
    | false => simp [budget,h,record,err,silent]
    | true =>
      have cap := space (by simp [record,err,h])
      have spec := Vec.push_spec xs (report s) cap
      cases step : xs.push (report s) <;> simp [step] at spec
      simp [budget,record,h,err,silent,step,spec]

#print axioms budget
#print axioms distinct
#print axioms delivery
end Wasm.Undefined
