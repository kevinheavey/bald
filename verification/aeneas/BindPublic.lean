import BindScan

/-! The error case compares the complete expression, including all
previous symbols. Successful publication replaces that list even when
the new expression has no symbol references. -/
open Aeneas Aeneas.Std Result element core.result.Result.Insts
namespace Wasm.Bind
variable {T : Type} (cb : Lookup T) (p : T) (n : Std.Usize)
    (f : Find) (law : ∀ k, cb.call p k = ok (f k))

include law

theorem direct (index : Std.U32) (old : Symbols) :
    let original : Expression := ⟨.Function index,old⟩
    match f (0#u8,index) with
    | none => Expression.bind_with cb original p n = ok (.Err missing,original)
    | some k => ∃ syms : Symbols, Expression.bind_with cb original p n =
        ok (.Ok (),⟨.Function k,syms⟩) ∧ syms.val = [(0#u8,k)] := by
  cases eq : f (0#u8,index) <;>
    simp [Expression.bind_with,law,eq,core.option.Option.ok_or,
      CoreOpsTry.branch,CoreOpsTry_traitFromResidualResult.from_residual,missing,lift]
  rfl

theorem decoded (d : Decoded) (old : Symbols) :
    ∃ out : Output, Expression.bind_with cb ⟨.Decoded d,old⟩ p n =
      ok (out.1,⟨out.2.1,out.2.2⟩) ∧ matchesPlan d old [] [] out (plan f n.val d.references.val) := by
  have blank : Writes [] (alloc.vec.Vec.new Symbol).val [] := .nil
  obtain ⟨out,run,h⟩ := collect cb p n d old _ f law d.references.val [] [] rfl blank
  refine ⟨out,?_,h⟩
  unfold scan at run
  simp only [List.length_nil] at run
  obtain ⟨status,body,syms⟩ := out
  simp [Expression.bind_with,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,run]

theorem atomic (d : Decoded) (old : Symbols) :
    let original : Expression := ⟨.Decoded d,old⟩
    match plan f n.val d.references.val with
    | .error e => Expression.bind_with cb original p n = ok (.Err e,original)
    | .ok (ys,ss) => ∃ (refs : alloc.vec.Vec Reference) (syms : Symbols),
        Expression.bind_with cb original p n =
          ok (.Ok (),⟨.Decoded ⟨d.bytes,refs⟩,syms⟩) ∧
          refs.val = ys ∧ syms.val = ss ∧ Writes d.references.val ss ys := by
  obtain ⟨out,run,h⟩ := decoded cb p n f law d old
  cases eq : plan f n.val d.references.val with
  | error e =>
    rw [eq,matchesPlan] at h
    subst out
    exact run
  | ok pair =>
    obtain ⟨ys,ss⟩ := pair
    rw [eq,matchesPlan] at h
    obtain ⟨refs,syms,rfl,values,indices⟩ := h
    exact ⟨refs,syms,run,values,indices,ordered _ _ _ eq⟩

theorem succeeds (d : Decoded) (old : Symbols) :
    (∃ updated, Expression.bind_with cb ⟨.Decoded d,old⟩ p n = ok (.Ok (),updated)) ↔
      ∀ x ∈ d.references.val, valid f n.val x := by
  have run := atomic cb p n f law d old
  rw [← good]
  cases eq : plan f n.val d.references.val with
  | error e =>
    simp only [eq] at run
    simp [run]
  | ok pair =>
    obtain ⟨ys,ss⟩ := pair
    simp only [eq] at run
    obtain ⟨refs,syms,step,_⟩ := run
    simp [step]

#print axioms direct
#print axioms decoded
#print axioms atomic
#print axioms succeeds
end Wasm.Bind
