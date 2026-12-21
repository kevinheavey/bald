import VariantDemand
import VariantSafety

/-! A weak definition can promote an existing row without overwriting
it. The replace decision sees the old head, even when the new class
was previously saved in a different slot. -/
open Aeneas Aeneas.Std Result variants Binding
namespace Wasm.Signature

variable {xs : Rows} {i n : Slot} {hit : Option Slot} {c : Std.U32} {p : Entry}

def Meets (xs : Rows) (old : Option Entry) (e : Entry) (u : Update) : Prop :=
  Safe xs e u (selected old (prior xs e.1) e) ∧
  u.append = grows old (prior xs e.1) e

theorem offered (v : Valid xs i) (old : head xs i = some p) (len : n.val = xs.length)
    (loc : Located xs c hit) (weak : Bool) :
    Meets xs (some p) (c,Defined weak) (offer i n p c weak hit) := by
  cases used : retained p.2 with
  | false =>
    have undef : defined p.2 = false := by
      cases binding : p.2 <;> simp_all [defined,retained]
    simp only [Meets,offer,used,selected,undef,grows,Option.isNone_some,Option.any_some,
      Bool.not_false,ite_true,Bool.and_false,Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false]
    exact ⟨Safe.discard old (v.alone old used) used _ _,rfl⟩
  | true =>
    have all := v.all old used
    cases hit with
    | none =>
      have absent : prior xs c = none := v.prior loc
      simp [Meets,offer,used,selected,absent,grows,show retained (Defined weak) = true from rfl,keep]
      exact Safe.append len all (c,Defined weak) loc rfl
    | some j =>
      have read := v.prior loc
      obtain ⟨b,found⟩ := loc
      rw [Option.bind_some,found] at read
      cases replace : weak && defined p.2 with
      | true =>
        simpa [Meets,offer,used,replace,selected,read,grows,keep] using
          (Safe.stay (p := (c,b)) (i := j) found all (c,Defined weak) false (by simp))
      | false =>
        simpa [Meets,offer,used,replace,selected,read,grows,write] using
          (Safe.retarget (p := (c,b)) (i := j) found all (c,Defined weak) rfl rfl)

theorem remember (loc : Located xs c hit) (called : Bool) :
    (called && hit.isNone) = true →
      Missing xs c ∧ retained (Undefined false called) = true := by
  cases hit with
  | none => intro yes; exact ⟨loc,by simpa [retained] using yes⟩
  | some _ => simp

end Wasm.Signature
