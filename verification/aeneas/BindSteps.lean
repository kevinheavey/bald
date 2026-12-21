import BindWrite

/-! The first pass changes only its private binding vector. Each error
returns the entire original body and original (possibly nonempty)
symbol vector. The transition for a type operand makes no lookup. -/
open Aeneas Aeneas.Std Result ControlFlow element core.result.Result.Insts
namespace Wasm.Bind

abbrev Lookup (T : Type) := core.ops.function.Fn T Symbol (Option Std.U32)
abbrev Scan := core.slice.iter.Iter Reference
abbrev Output := Outcome × Body × Symbols

def kept (d : Decoded) (old : Symbols) (e : Str) : Output :=
  (.Err e,.Decoded d,old)

variable {T : Type} (cb : Lookup T) (p : T) (n : Std.Usize)
    (d : Decoded) (old bound : Symbols)

abbrev tick (it : Scan) :=
  Expression.bind_with_loop0.body cb old p n d.bytes d.references it bound

theorem checkType {it next : Scan} {x : Reference}
    (read : core.slice.iter.IteratorSliceIter.next it = ok (some x,next))
    (h : typeRef x) :
    tick cb p n d old bound it =
      ok (if x.index.val < n.val then cont (next,bound) else done (kept d old invalid)) := by
  unfold typeRef at h
  simp [tick,Expression.bind_with_loop0.body,read,operand,h,lift,invalid,kept]
  split <;> split <;> first | rfl | omega

theorem reject {it next : Scan} {x : Reference}
    (read : core.slice.iter.IteratorSliceIter.next it = ok (some x,next))
    (ordinary : ¬typeRef x) (failure : cb.call p (key x) = ok none) :
    tick cb p n d old bound it = ok (done (kept d old missing)) := by
  simp [typeRef] at ordinary
  unfold key at failure
  simp [tick,Expression.bind_with_loop0.body,read,operand,ordinary,failure,
    core.option.Option.ok_or,CoreOpsTry.branch,CoreOpsTry_traitFromResidualResult.from_residual,
    kept,missing]

theorem add {it next : Scan} {x : Reference} {k : Std.U32}
    (read : core.slice.iter.IteratorSliceIter.next it = ok (some x,next))
    (ordinary : ¬typeRef x) (found : cb.call p (key x) = ok (some k))
    (space : bound.val.length < Std.Usize.max) :
    ∃ b, tick cb p n d old bound it = ok (cont (next,b)) ∧
      b.val = bound.val ++ [(code x.kind,k)] := by
  have push := alloc.vec.Vec.push_spec bound (code x.kind,k) space
  cases run : alloc.vec.Vec.push bound (code x.kind,k) <;> simp [run] at push
  refine ⟨_,?_,push⟩
  simp [typeRef] at ordinary
  unfold key at found
  simp [tick,Expression.bind_with_loop0.body,read,operand,ordinary,found,
    core.option.Option.ok_or,CoreOpsTry.branch,run]

theorem publish {it : Scan} {out : List Reference}
    (read : core.slice.iter.IteratorSliceIter.next it = ok (none,it))
    (h : Writes d.references.val bound.val out) :
    ∃ refs : alloc.vec.Vec Reference, tick cb p n d old bound it =
      ok (done (.Ok (),.Decoded ⟨d.bytes,refs⟩,bound)) ∧ refs.val = out := by
  obtain ⟨v,back,run,eq⟩ := writeback d.references bound h
  refine ⟨⟨(back v).slice⟩,?_,eq⟩
  have go : Expression.bind_with_loop0_loop0 ⟨d.references.slice,0⟩ (fun x => x)
      ⟨bound.deref,0⟩ = ok (v,back) := run
  simp [tick,Expression.bind_with_loop0.body,read,core.slice.Slice.iter,
    alloc.vec.IntoIteratorMutVec.into_iter,go]

#print axioms checkType
#print axioms reject
#print axioms add
#print axioms publish
end Wasm.Bind
