import WrapSearch

/-! The next pending index is the only possible query. Exhaustion
returns false without evaluating the supplied callback. -/
open Aeneas Aeneas.Std Result Wasm.Text wrap
namespace Wasm.Wrap

variable {T : Type} (cb : core.ops.function.FnOnce T Str Bool)

def cursor (s : Slice String) (i : Nat) (v : ResolvedWraps) : WrapResolution :=
  ⟨⟨s,i⟩,v⟩

theorem observe (state : WrapResolution) :
    ∃ s, WrapResolution.names state = ok s ∧ s.val = state.selected.val ∧
      WrapResolution.finish state = ok state.selected ∧
      ResolvedWraps.names state.selected = ok s := by
  exact ⟨_,rfl,Slice.from_val ..,rfl,rfl⟩

theorem stop (s : Slice String) (i : Nat) (v : ResolvedWraps)
    (done : s.val.drop i = []) (p : T) :
    WrapResolution.next cb (cursor s i v) p = ok (false,cursor s i v) := by
  have over := List.drop_eq_nil_iff.mp done
  simp [WrapResolution.next,cursor,core.slice.iter.IteratorSliceIter.next,Nat.not_lt_of_ge over]

theorem move (s : Slice String) (i : Nat) {x : String} {xs : List String}
    (tail : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩) ∧
      s.val.drop (i+1) = xs := by
  have present : s.val[i]? = some x := by rw [← List.head?_drop,tail]; rfl
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp present
  constructor
  · simp [core.slice.iter.IteratorSliceIter.next,valid]
    rfl
  · rw [← List.drop_drop,tail]; rfl

theorem query (s : Slice String) (i : Nat) (v : ResolvedWraps) {x : String} {xs : List String}
    (tail : s.val.drop i = x :: xs) (q : Str) (read : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow x = ok q)
    (p : T) :
    WrapResolution.next cb (cursor s i v) p = (do
      let present ← cb.call_once p q
      if present || supported v.val x then
        let w ← alloc.vec.Vec.push v x
        ok (true,cursor s (i+1) w)
      else
        ok (true,cursor s (i+1) v)) := by
  have eq := (alloc.string.String.bytes_of_borrow read).symm
  have prev := prior cb (cursor s (i+1) v) q x eq
  simp only [cursor] at prev
  unfold cursor
  rw [WrapResolution.next]
  dsimp only
  rw [(move s i tail).1,bind_ok]
  let write : Result (Bool × WrapResolution) := do
    let copy ← alloc.string.String.Insts.CoreCloneClone.clone x
    let w ← alloc.vec.Vec.push v copy
    ok (true,cursor s (i+1) w)
  change (do
    let text ← alloc.string.String.Insts.CoreBorrowBorrowStr.borrow x
    let a ← alias_target text
    let b ← cb.call_once p text
    if b then write else
      let found ← core.option.Option.is_some_and (searchFn cb) a (cursor s (i+1) v)
      if found then write else ok (true,cursor s (i+1) v)) = _
  have ready {A B : Type} (a : A) (k : A → Result B) : ((ok a : Result A) >>= k) = k a := bind_ok a k
  simp only [read,ready,lookup]
  apply congrArg (fun k : Bool → Result (Bool × WrapResolution) => cb.call_once p q >>= k)
  funext b
  cases b <;> simp [write,cursor,prev,ready,alloc.string.String.Insts.CoreCloneClone.clone]

theorem answer (s : Slice String) (i : Nat) (v : ResolvedWraps) {x : String} {xs : List String}
    (tail : s.val.drop i = x :: xs) (q : Str) (read : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow x = ok q)
    (p : T) (b : Bool) (response : cb.call_once p q = ok b)
    (space : v.val.length < Std.Usize.max) :
    ∃ w, WrapResolution.next cb (cursor s i v) p = ok (true,cursor s (i+1) w) ∧
      w.val = consider v.val x b := by
  rw [query cb s i v tail q read p,response,bind_ok]
  unfold consider
  split
  · have push := alloc.vec.Vec.push_spec v x space
    cases add : alloc.vec.Vec.push v x <;> simp [add] at push
    exact ⟨_,by rw [bind_ok],push⟩
  · exact ⟨v,rfl,rfl⟩

#print axioms observe
#print axioms stop
#print axioms move
#print axioms query
#print axioms answer
end Wasm.Wrap
