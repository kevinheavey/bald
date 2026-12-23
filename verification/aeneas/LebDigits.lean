import BinaryRead
import Straight

/-! The base-128 numbers that a reader of LEB128 bytes may find: at most ten digits, low digit first, in bytes whose
high bit says that another follows. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_binary_read
set_option linter.unusedSimpArgs false

abbrev Bytes := List Std.U8

/-- The digits as one number, low digit first. -/
def value : Bytes → Nat
  | [] => 0
  | d :: ds => d.val % 128 + 128 * value ds

/-- A signed number is negative if its last digit has the sign bit. -/
def number (signed : Bool) (ds : Bytes) : Int :=
  value ds - if signed ∧ 64 ≤ (ds.getLast?.elim 0 (·.val)) % 128 then (128 : Int) ^ ds.length else 0

def fits (signed : Bool) (n : Int) : Prop := if signed then -2 ^ 63 ≤ n ∧ n < 2 ^ 63 else 0 ≤ n ∧ n < 2 ^ 64

instance (signed : Bool) (n : Int) : Decidable (fits signed n) := by unfold fits; infer_instance

inductive Outcome where
  | number (n : Int)
  | failure (e : leb128.Leb128Error)

/-- What a reader finds at the start of `l`, and the number of bytes that it reads. -/
def decoded (signed : Bool) (l : Bytes) : Outcome × Nat :=
  let n := min 10 (l.findIdx (fun b => b.val < 128) + 1)
  let ds := l.take n
  if l.length < n then (.failure .Truncated,l.length)
  else if ¬ fits signed (number signed ds) then (.failure .Overflow,n)
  else if 128 ≤ ds.getLast?.elim 0 (·.val) then (.failure .TooLong,n)
  else (.number (number signed ds),n)

/-- The first `k` bytes all announce another one. -/
def Open (l : Bytes) (k : Nat) : Prop := k ≤ l.length ∧ ∀ i, (h : i < l.length) → i < k → 128 ≤ l[i].val

theorem value_lt (ds : Bytes) : value ds < 128 ^ ds.length := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih => simp only [value,List.length_cons,Nat.pow_succ]; have := Nat.mod_lt d.val (by decide : 0 < 128); omega

theorem value_snoc (ds : Bytes) (d : Std.U8) : value (ds ++ [d]) = value ds + d.val % 128 * 128 ^ ds.length := by
  induction ds with
  | nil => simp [value]
  | cons e ds ih => simp only [List.cons_append,value,ih,List.length_cons,Nat.pow_succ]; ring

theorem value_take (l : Bytes) (k : Nat) (h : k < l.length) :
    value (l.take (k + 1)) = value (l.take k) + l[k].val % 128 * 128 ^ k := by
  rw [List.take_succ_eq_append_getElem h,value_snoc,List.length_take,Nat.min_eq_left (by omega)]

private theorem search {l : Bytes} {k : Nat} (o : Open l k) : k ≤ l.findIdx (fun b => b.val < 128) := by
  by_contra h
  have low : l.findIdx (fun b => b.val < 128) < l.length := by have := o.1; omega
  have := List.findIdx_getElem (w := low)
  have := o.2 _ low (by omega)
  simp_all; omega

theorem decoded_short {signed : Bool} {l : Bytes} (o : Open l l.length) (h : l.length < 10) :
    decoded signed l = (.failure .Truncated,l.length) := by
  have := search o
  unfold decoded
  rw [ite_eq_left (by omega)]

private theorem decoded_at {signed : Bool} {l : Bytes} {k : Nat} (h : k < l.length)
    (n : min 10 (l.findIdx (fun b => b.val < 128) + 1) = k + 1) :
    decoded signed l = if ¬ fits signed (number signed (l.take (k + 1))) then (.failure .Overflow,k + 1)
      else if 128 ≤ l[k].val then (.failure .TooLong,k + 1) else (.number (number signed (l.take (k + 1))),k + 1) := by
  unfold decoded
  simp only [n]
  rw [ite_eq_right (by omega)]
  have last : (l.take (k + 1)).getLast? = some l[k] := by
    rw [List.take_succ_eq_append_getElem h,List.getLast?_concat]
  simp [last]

theorem decoded_end {signed : Bool} {l : Bytes} {k : Nat} (o : Open l k) (h : k < l.length) (small : k < 10) (last : l[k].val < 128) :
    decoded signed l = if fits signed (number signed (l.take (k + 1))) then (.number (number signed (l.take (k + 1))),k + 1)
      else (.failure .Overflow,k + 1) := by
  have a := search o
  have b : l.findIdx (fun b => b.val < 128) ≤ k := by
    by_contra c
    have := List.not_of_lt_findIdx (xs := l) (p := fun b => decide (b.val < 128)) (i := k) (by omega)
    simp [last] at this
  rw [decoded_at h (by omega)]
  split <;> simp_all

theorem decoded_long {signed : Bool} {l : Bytes} (o : Open l 9) (h : 9 < l.length) (last : 128 ≤ l[9].val) :
    decoded signed l = if fits signed (number signed (l.take 10)) then (.failure .TooLong,10) else (.failure .Overflow,10) := by
  have a := search o
  rw [decoded_at h (by omega)]
  split <;> simp_all

/-- A number is longer than the bytes that all announce another one. -/
theorem decoded_after {signed : Bool} {l : Bytes} {k n : Nat} {v : Int} (o : Open l k) (small : k < 10)
    (is : decoded signed l = (.number v,n)) : k < n ∧ n ≤ l.length := by
  have a := search o
  unfold decoded at is
  simp only at is
  split at is
  · simp at is
  split at is
  · simp at is
  split at is
  · simp at is
  simp only [Prod.mk.injEq] at is
  omega

end bald_binary_read
