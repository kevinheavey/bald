import BindPublic

/-! Read off the observable ordering directly from the final records.
The span, kind and any type index are immutable. Removing type entries
from the result gives precisely the new symbol vector. -/
open Aeneas Aeneas.Std Result element
namespace Wasm.Bind

def literal (r : Reference) :=
  (r.start,r.«end»,r.kind,if typeRef r then some r.index else none)

def linked (r : Reference) := if typeRef r then none else some (key r)

theorem Writes.layout {xs ss ys} (h : Writes xs ss ys) :
    ys.map literal = xs.map literal ∧ ys.filterMap linked = ss := by
  induction h with
  | nil => simp
  | @keep x xs ss ys ht _ ih =>
    simp [linked,ht,ih]
  | @replace x xs ss ys j ht _ ih =>
    have unchanged : literal {x with index := j} = literal x := by
      simp only [literal,typeRef] at *
      simp [ht]
    simp only [List.map_cons,unchanged,ih.1,List.filterMap_cons,ih.2]
    unfold typeRef at ht
    simp only [linked,typeRef,ite_eq_right ht,key]
    simp

variable {T : Type} (cb : Lookup T) (p : T) (n : Std.Usize)
    (f : Find) (law : ∀ k, cb.call p k = ok (f k))

include law

theorem publication (d : Decoded) (old : Symbols) (allowed : ∀ x ∈ d.references.val, valid f n.val x) :
    ∃ (refs : alloc.vec.Vec Reference) (syms : Symbols),
      Expression.bind_with cb ⟨.Decoded d,old⟩ p n = ok (.Ok (),⟨.Decoded ⟨d.bytes,refs⟩,syms⟩) ∧
      refs.val.map literal = d.references.val.map literal ∧ refs.val.filterMap linked = syms.val := by
  obtain ⟨⟨ys,ss⟩,eq⟩ := (good f n.val d.references.val).mpr allowed
  have ok' := atomic cb p n f law d old
  simp only [eq] at ok'
  obtain ⟨refs,syms,run,values,indices,writes⟩ := ok'
  exact ⟨refs,syms,run,by rw [values,indices]; exact writes.layout⟩

/-- Includes the earlier two-record check with type count two and
a lookup accepting just the indices zero and one, for every pair of
encodings and arbitrary prior symbols. -/
theorem commonLimit (d : Decoded) (old : Symbols)
    (same : ∀ k, (f k).isSome = true ↔ k.2.val < n.val) :
    (∃ updated, Expression.bind_with cb ⟨.Decoded d,old⟩ p n = ok (.Ok (),updated)) ↔
      ∀ r ∈ d.references.val, r.index.val < n.val := by
  rw [succeeds cb p n f law]
  simp [valid,same,key]

#print axioms Writes.layout
#print axioms publication
#print axioms commonLimit
end Wasm.Bind
