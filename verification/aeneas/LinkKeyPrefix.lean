import KeyPrefix
import LinkKeyNumbering

/-! Exclusive prefix sums give each shard a range of global IDs.
The payload of a shard is immaterial to its two counts. -/
open Aeneas Aeneas.Std Result ControlFlow KeyPrefix
namespace LinkReference.Keys
set_option maxHeartbeats 3500000

abbrev Counts (α : Type) := Std.U32 × Std.U32 × α

variable {α : Type}

def width (x : Counts α) : Nat := x.1.val + x.2.1.val

def sum (ns : List (Counts α)) := (ns.map width).sum

def before (ns : List (Counts α)) (i : Nat) := sum (ns.take i)

def checked (n : Nat) : Option Std.U32 := if n < 2^32 then some (narrow n) else none

theorem complete_sum (ns : List (Counts α)) : before ns ns.length = sum ns := by
  simp [before]

theorem before_le (ns : List (Counts α)) {i j : Nat} (le : i ≤ j) :
    before ns i ≤ before ns j := by
  have split : ns.take j = ns.take i ++ (ns.drop i).take (j-i) := by
    rw [← List.take_add,Nat.add_sub_of_le le]
  rw [before,before,split,sum,sum,List.map_append,List.sum_append]
  omega

theorem before_step {ns : List (Counts α)} {i : Nat} (lt : i < ns.length) :
    before ns (i+1) = before ns i + width ns[i] := by
  rw [before,before,List.take_succ_eq_append_getElem lt,sum,sum,List.map_append,List.sum_append]
  simp

theorem checked_add (a b : Std.U32) : a.checked_add b = checked (a.val + b.val) := by
  have spec := Std.U32.checked_add_bv_spec a b
  cases h : a.checked_add b with
  | none =>
    rw [h] at spec
    rw [checked,ite_eq_right (by scalar_tac)]
  | some z =>
    rw [h] at spec
    have fit : a.val + b.val < 2^32 := by scalar_tac
    rw [checked,ite_eq_left fit]
    exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans (narrow_val fit).symm))

theorem push (ns : Slice (Counts α)) (bs : Bases) (total : Std.U32)
    {i j : Std.Usize} (inside : i.val < ns.val.length) (room : i.val < bs.val.length)
    (inc : i + 1#usize = ok j) (eq : total.val = before ns.val i.val) :
    global_bases_loop.body ns bs total i =
      ok (match checked (before ns.val (i.val+1)) with
        | some v => cont (bs.set i total,v,j)
        | none => done (none,bs.set i total)) := by
  have lt : i < Slice.len ns := by simpa using inside
  have read : Slice.index_usize ns i = ok ns.val[i.val] := by simp [Slice.index_usize,inside]; rfl
  have write : Slice.index_mut_usize bs i = ok (bs.val[i.val],bs.set i) := by
    simp [Slice.index_mut_usize,Slice.index_usize,room]
  rw [global_bases_loop.body,ite_eq_left lt,read,bind_ok,before_step inside,← eq]
  generalize ns.val[i.val] = triple
  obtain ⟨a,b,v⟩ := triple
  by_cases fit : total.val + a.val < 2^32
  · have first : total.checked_add a = some (narrow (total.val + a.val)) := by
      rw [checked_add,checked,ite_eq_left fit]
    have second : (narrow (total.val + a.val)).checked_add b = checked (total.val + (a.val + b.val)) := by
      rw [checked_add,narrow_val fit,add_assoc]
    have step : i + 1#usize = ok j ∧ Std.Usize.wrapping_add i 1#usize = j :=
      ⟨inc,Result.ok_injective (bothInc inc).2⟩
    cases h : checked (total.val + (a.val + b.val)) <;>
      simp [width,write,lift,first,core.option.Try.branch,second,h,step,core.option.FromResidual.from_residual]
  · have first : total.checked_add a = none := by rw [checked_add,checked,ite_eq_right fit]
    have big : checked (total.val + (a.val + b.val)) = none := by
      rw [checked,ite_eq_right (by omega)]
    simp [width,write,lift,first,core.option.Try.branch,core.option.FromResidual.from_residual,big]

end LinkReference.Keys
