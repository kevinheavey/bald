import BindBorrow

/-! The second pass cannot exhaust the bound-symbol iterator early.
It advances exactly once for each non-type operand. -/
open Aeneas Aeneas.Std Result ControlFlow element
namespace Wasm.Bind

theorem scatter (s : Slice Reference) (syms : Slice Symbol)
    {xs ss ys} (aligned : Writes xs ss ys)
    (i j : Nat) (back : Back) (saved : List Reference) (room : i ≤ s.val.length)
    (source : s.val.drop i = xs) (pending : syms.val.drop j = ss)
    (done : Prefix back i saved) :
    Expression.bind_with_loop0_loop0 ⟨s,i⟩ back ⟨syms,j⟩
      ⦃ r => (r.2 r.1).slice.val = saved ++ ys ⦄ := by
  induction aligned generalizing i j back saved with
  | nil =>
    have stop : ¬i < s.val.length := by simpa using source
    rw [Expression.bind_with_loop0_loop0,loop.eq_def]
    simp [Expression.bind_with_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,
      stop,done ⟨s,i⟩ room,source]
  | @keep x xs ss ys ht _ ih =>
    obtain ⟨read,inRange,rest⟩ := consume s i source
    have go := ih (i+1) j _ _ inRange rest pending (extend done x)
    unfold Expression.bind_with_loop0_loop0 at go
    rw [Expression.bind_with_loop0_loop0,loop.eq_def]
    unfold typeRef at ht
    simpa [Expression.bind_with_loop0_loop0.body,read,operand,ht] using go
  | @replace x xs ss ys k ht _ ih =>
    obtain ⟨read,inRange,rest⟩ := consume s i source
    obtain ⟨index,more⟩ := advance syms j pending
    have go := ih (i+1) (j+1) _ _ inRange rest more (extend done {x with index := k})
    unfold Expression.bind_with_loop0_loop0 at go
    rw [Expression.bind_with_loop0_loop0,loop.eq_def]
    unfold typeRef at ht
    simp at ht
    simpa [Expression.bind_with_loop0_loop0.body,read,operand,ht,index,
      core.option.Option.expect,Result.ofOption] using go

theorem writeback (v : alloc.vec.Vec Reference) (symbols : Symbols)
    {out : List Reference} (h : Writes v.val symbols.val out) :
    ∃ it back, Expression.bind_with_loop0_loop0 ⟨v.slice,0⟩ id ⟨symbols.deref,0⟩ =
      ok (it,back) ∧ (back it).slice.val = out := by
  have start : Prefix id 0 [] := by intro t _; simp
  have go := scatter v.slice symbols.deref h 0 0 id [] (by omega) (by simp [alloc.vec.Vec.val])
    (by simp [alloc.vec.Vec.deref]) start
  cases eq : Expression.bind_with_loop0_loop0 ⟨v.slice,0⟩ id ⟨symbols.deref,0⟩ <;> simp [eq] at go
  exact ⟨_,_,rfl,go⟩

#print axioms scatter
#print axioms writeback
end Wasm.Bind
