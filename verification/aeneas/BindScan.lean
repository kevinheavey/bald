import BindSteps

/-! While scanning, the prefix has been validated and symbols have
been collected in order. The original storage remains intact until the
successful scan hands both lists to the writeback loop. -/
open Aeneas Aeneas.Std Result ControlFlow element
namespace Wasm.Bind

def matchesPlan (d : Decoded) (old : Symbols)
    (saved : List Reference) (collected : List Symbol) (out : Output) : Plan → Prop
  | .error e => out = kept d old e
  | .ok (ys,ss) => ∃ (refs : alloc.vec.Vec Reference) (syms : Symbols),
      out = (.Ok (),.Decoded ⟨d.bytes,refs⟩,syms) ∧
      refs.val = saved ++ ys ∧ syms.val = collected ++ ss

theorem accept (d : Decoded) (old : Symbols) (saved : List Reference)
    (collected : List Symbol) (out : Output) (x : Reference) (more : List Symbol) (t : Plan) :
    matchesPlan d old saved collected out (prepend x more t) ↔
      matchesPlan d old (saved ++ [x]) (collected ++ more) out t := by
  cases t <;> simp [prepend,matchesPlan]

variable {T : Type} (cb : Lookup T) (p : T) (n : Std.Usize)
    (d : Decoded) (old bound : Symbols)

abbrev scan (it : Scan) :=
  Expression.bind_with_loop0 cb it old p n d.bytes d.references bound

theorem stop {it : Scan} {out : Output} (step : tick cb p n d old bound it = ok (done out)) :
    scan cb p n d old bound it = ok out := by
  unfold tick at step
  rw [scan,Expression.bind_with_loop0,loop.eq_def]
  simp [step]

theorem more {it next : Scan} {b : Symbols} (step : tick cb p n d old bound it = ok (cont (next,b))) :
    scan cb p n d old bound it = scan cb p n d old b next := by
  unfold tick at step
  unfold scan Expression.bind_with_loop0
  rw [loop.eq_def]
  simp [step]

theorem collect (f : Find) (law : ∀ k, cb.call p k = ok (f k))
    (xs seen saved : List Reference)
    (source : d.references.val = seen ++ xs)
    (prefixOk : Writes seen bound.val saved) :
    ∃ out, scan cb p n d old bound ⟨d.references.deref,seen.length⟩ = ok out ∧
      matchesPlan d old saved bound.val out (plan f n.val xs) := by
  induction xs generalizing seen saved bound with
  | nil =>
    rw [List.append_nil] at source
    subst seen
    have read : core.slice.iter.IteratorSliceIter.next ⟨d.references.deref,d.references.val.length⟩ =
        ok (none,⟨d.references.deref,d.references.val.length⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,alloc.vec.Vec.deref]
    obtain ⟨refs,step,values⟩ := publish cb p n d old bound read prefixOk
    exact ⟨_,stop cb p n d old bound step,refs,bound,rfl,
      by simpa using values,by simp⟩
  | cons x xs ih =>
    have rest : d.references.deref.val.drop seen.length = x :: xs := by
      simp [alloc.vec.Vec.deref,source]
    have read := (advance _ _ rest).1
    have source' : d.references.val = (seen ++ [x]) ++ xs := by simpa using source
    by_cases ht : typeRef x
    · have step := checkType cb p n d old bound read ht
      by_cases valid : x.index.val < n.val
      · rw [ite_eq_left valid] at step
        have ready : Writes (seen ++ [x]) bound.val (saved ++ [x]) := by
          simpa using prefixOk.append (.keep ht .nil)
        obtain ⟨out,run,match'⟩ := ih bound _ _ source' ready
        refine ⟨out,?_,?_⟩
        · rw [more cb p n d old bound step]
          simpa using run
        · simpa only [plan,ite_eq_left ht,ite_eq_left valid,accept,List.append_nil] using match'
      · rw [ite_eq_right valid] at step
        exact ⟨_,stop cb p n d old bound step,by rw [plan,ite_eq_left ht,ite_eq_right valid]; rfl⟩
    · have call := law (key x)
      cases eq : f (key x) with
      | none =>
        rw [eq] at call
        have step := reject cb p n d old bound read ht call
        exact ⟨_,stop cb p n d old bound step,by rw [plan,ite_eq_right ht,eq]; rfl⟩
      | some k =>
        rw [eq] at call
        have space : bound.val.length < Std.Usize.max := by
          have limit := d.references.property
          rw [source,List.length_append,List.length_cons] at limit
          have le := prefixOk.bound.1
          omega
        obtain ⟨b,step,change⟩ := add cb p n d old bound read ht call space
        have ready : Writes (seen ++ [x]) b.val (saved ++ [{x with index := k}]) := by
          rw [change]; exact prefixOk.append (.replace ht .nil)
        obtain ⟨out,run,match'⟩ := ih b _ _ source' ready
        refine ⟨out,?_,?_⟩
        · rw [more cb p n d old bound step]
          simpa using run
        · rw [plan,ite_eq_right ht,eq]
          exact (accept ..).mpr (by rw [← change]; exact match')

#print axioms accept
#print axioms stop
#print axioms more
#print axioms collect
end Wasm.Bind
