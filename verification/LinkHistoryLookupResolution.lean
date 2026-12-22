import LinkHistoryLookupTyped

/-! Resolution may return different addresses. Keep both real winners
and the exact value returned in each layout. In particular an unresolved
weak reference is not interchangeable with a definition at zero. -/
namespace LinkHistoryLookup
open Relr.Dynamic

inductive Corresponding (dw : Bool) (xs ys : List Symbol) (r t : Symbol) :
    Option Nat → Option Nat → Prop where
  | localRef (localOnly : r.bindLocal || r.visibility != 0)
      (valid : r.defined && r.visibility ≤ 3) :
      Corresponding dw xs ys r t (some r.addr) (some t.addr)
  | invalid (localOnly : r.bindLocal || r.visibility != 0)
      (bad : (r.defined && r.visibility ≤ 3) = false) : Corresponding dw xs ys r t none none
  | bound {u v : Symbol} (visible : (r.bindLocal || r.visibility != 0) = false)
      (left : SelectedWith dw xs r u) (right : SelectedWith dw ys t v)
      (same : erase u = erase v) : Corresponding dw xs ys r t (some u.addr) (some v.addr)
  | absent (visible : (r.bindLocal || r.visibility != 0) = false)
      (left : Relr.Dynamic.search dw xs r = none) (right : Relr.Dynamic.search dw ys t = none) :
      Corresponding dw xs ys r t (if r.weak then some 0 else none) (if r.weak then some 0 else none)

theorem Same.resolve {xs ys : List Symbol} (h : Same xs ys) (dw : Bool) {r t : Symbol}
    (ref : erase r = erase t) :
    Corresponding dw xs ys r t (resolveWith dw xs r) (resolveWith dw ys t) := by
  have same := h.search dw ref
  have localRef : (t.bindLocal || t.visibility != 0) = (r.bindLocal || r.visibility != 0) :=
    congrArg (fun s => s.bindLocal || s.visibility != 0) ref.symm
  have valid : (t.defined && t.visibility ≤ 3) = (r.defined && r.visibility ≤ 3) :=
    congrArg (fun s => s.defined && s.visibility ≤ 3) ref.symm
  have weak : t.weak = r.weak := (congrArg Symbol.weak ref).symm
  unfold resolveWith
  rw [localRef,valid,weak]
  cases bound : (r.bindLocal || r.visibility != 0) with
  | true =>
    cases ok : (r.defined && r.visibility ≤ 3) with
    | true => exact .localRef bound ok
    | false => exact .invalid bound ok
  | false =>
    cases left : Relr.Dynamic.search dw xs r <;> cases right : Relr.Dynamic.search dw ys t <;>
      rw [left,right] at same
    · exact .absent bound left right
    · contradiction
    · contradiction
    · exact .bound bound ((selected_iff ..).mp left) ((selected_iff ..).mp right) (Option.some.inj same)

end LinkHistoryLookup
