import VariantOffer

/-! A direct request may append a signature and strengthen the old
head in the same step. An indirect one never creates a second class. -/
open Aeneas Aeneas.Std Result variants Binding
namespace Wasm.Signature

variable {xs : Rows} {i : Slot} {a c : Std.U32} {w : Bool} {hit : Option Slot}

theorem absent (v : Valid xs i) (loc : Located xs c hit) :
    (prior xs c).isNone = hit.isNone := by
  rw [v.prior loc]
  cases hit with
  | none => rfl
  | some j =>
    obtain ⟨b,found⟩ := loc
    simp [found]

theorem saved (v : Valid xs i) (old : head xs i = some (a,Defined w)) (loc : Located xs c hit)
    (weak called : Bool) :
    Meets xs (some (a,Defined w)) (c,Undefined weak called)
      (request i (a,Defined w) c weak called hit) := by
  have all := v.all old rfl
  simpa [Meets,request,keep,grows,selected,retained,absent v loc] using
    Safe.stay old all (c,Undefined weak called) (called && hit.isNone) (remember loc called)

theorem merge (v : Valid xs i) (old : head xs i = some (a,Undefined w true))
    (loc : Located xs c hit) (weak called : Bool) :
    Meets xs (some (a,Undefined w true)) (c,Undefined weak called)
      (request i (a,Undefined w true) c weak called hit) := by
  have all := v.all old rfl
  simp [Meets,request,write,grows,selected,retained,absent v loc]
  refine ⟨?_,.inr ⟨_,old,.inr rfl,.inl rfl⟩,.inr ⟨all,rfl⟩⟩
  intro add
  exact ⟨(remember loc called add).1,.inr (remember loc called add).2⟩

theorem disposable (v : Valid xs i) (old : head xs i = some (a,Undefined w false))
    (loc : Located xs c hit) (weak called : Bool) :
    Meets xs (some (a,Undefined w false)) (c,Undefined weak called)
      (request i (a,Undefined w false) c weak called hit) := by
  have single := v.alone old rfl
  have same : c = a → hit = some i := by
    intro eq
    exact v.agrees loc _ old eq
  by_cases eq : c = a
  · specialize same eq
    subst c hit
    simp [Meets,request,grows,selected,write,retained]
    exact Safe.discard old single rfl _ _
  · have ne : c.val ≠ a.val := fun h => eq (UScalar.eq_of_val_eq h)
    cases called <;> simp [Meets,request,grows,selected,write,retained,ne]
    · exact Safe.discard old single rfl _ _
    · exact Safe.discard old single rfl _ _

theorem permitted (v : Valid xs i) {n : Slot} (len : n.val = xs.length)
    (e : Entry) (loc : Located xs e.1 hit) :
    Meets xs (head xs i) e (policy i n (head xs i) e hit) := by
  cases old : head xs i with
  | none =>
    have empty : xs = [] := v.current.resolve_right (by
      intro bound
      simp [head,List.getElem?_eq_getElem bound] at old)
    exact ⟨Safe.first len empty e,rfl⟩
  | some p =>
    obtain ⟨c,b⟩ := e
    cases b with
    | Defined weak => exact offered v old len loc weak
    | Undefined weak called =>
      obtain ⟨a,x⟩ := p
      cases x with
      | Defined _ => exact saved v old loc weak called
      | Undefined _ d =>
        cases d
        · exact disposable v old loc weak called
        · exact merge v old loc weak called

#print axioms permitted

end Wasm.Signature
