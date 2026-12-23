import MemoryAdvice
import Straight

/-! Splitting one page range gives consecutive pieces of 32 MiB and a shorter last one. -/
open Aeneas Aeneas.Std Result bald_memory_advice core.iter.adapters core.iter.traits.iterator
namespace AdviceChunks

set_option linter.unusedSimpArgs false
-- Each overflow mode runs one of the alternatives below.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Span := Std.Usize × Std.Usize
abbrev ranges := IteratorRange core.iter.range.StepUsize

/-- The pieces cover `a` up to `b` in order: each is 32 MiB long, or ends at `b`. -/
inductive Tiles (b : Nat) : Nat → List Span → Prop
  | nil : Tiles b b []
  | cons {a : Nat} (c : Span) (rest : List Span) (first : c.1.val = a) (more : a < b)
      (size : c.2.val = min (2^25) (b - a)) (tail : Tiles b (a + c.2.val) rest) : Tiles b a (c :: rest)

/-- The offsets at which the pieces of `len` bytes start, from `a` on. -/
inductive Offsets (step len : Nat) : Nat → List Std.Usize → Prop
  | nil {a : Nat} (done : len ≤ a) : Offsets step len a []
  | cons (x : Std.Usize) (rest : List Std.Usize) (more : x.val < len)
      (tail : Offsets step len (min (x.val + step) len) rest) : Offsets step len x.val (x :: rest)

theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

theorem skip (n : Nat) (lo hi : Std.Usize) (h : lo.val ≤ hi.val) :
    ∃ j : Std.Usize, j.val = min (lo.val + n) hi.val ∧ step_by.skipN ranges ⟨lo,hi⟩ n = ok ⟨j,hi⟩ := by
  induction n generalizing lo with
  | zero => exact ⟨lo,by omega,rfl⟩
  | succ n ih =>
    by_cases more : lo.val < hi.val
    · obtain ⟨j,val,next⟩ := advance lo hi more
      obtain ⟨k,kv,run⟩ := ih j (by omega)
      refine ⟨k,by omega,?_⟩
      rw [step_by.skipN]
      simp only [next,bind_ok]
      exact run
    · refine ⟨lo,by omega,?_⟩
      rw [step_by.skipN]
      simp only [stop lo hi more,bind_ok]
      rfl

theorem stepped (step lo hi : Std.Usize) (pos : 0 < step.val) (h : lo.val ≤ hi.val) :
    ∃ xs, (IteratorStepBy ranges).Yields ⟨⟨lo,hi⟩,step⟩ xs ∧ Offsets step.val hi.val lo.val xs := by
  generalize e : hi.val - lo.val = n
  induction n using Nat.strongRecOn generalizing lo with
  | _ n ih =>
    by_cases more : lo.val < hi.val
    · obtain ⟨j,val,next⟩ := advance lo hi more
      obtain ⟨k,kv,run⟩ := skip (step.val - 1) j hi (by omega)
      have kv' : k.val = min (lo.val + step.val) hi.val := by omega
      obtain ⟨xs,ys,o⟩ := ih (hi.val - k.val) (by omega) k (by omega) rfl
      refine ⟨lo :: xs,.cons (t := ⟨⟨k,hi⟩,step⟩) ?_ ys,.cons lo xs more (kv' ▸ o)⟩
      change step_by.IteratorStepBy.next ranges _ = _
      simp only [step_by.IteratorStepBy.next,next,bind_ok]
      change (do let iter ← step_by.skipN ranges ⟨j,hi⟩ (step.val - 1); ok _) = _
      simp only [run,bind_tc_ok]
    · refine ⟨[],.nil (t := ⟨⟨lo,hi⟩,step⟩) ?_,.nil (by omega)⟩
      change step_by.IteratorStepBy.next ranges _ = _
      simp only [step_by.IteratorStepBy.next,stop lo hi more,bind_ok]
      rfl

theorem size : ∃ c : Std.Usize, pages.discard_chunks.CHUNK = ok c ∧ c.val = 2^25 := by
  have big := Std.Usize.max_def
  have bits := System.Platform.numBits_eq
  obtain ⟨c,run,v,_⟩ := Straight.result (Std.Usize.ShiftLeft_IScalar_spec 32#usize 20#i32 (by decide)
    (by rcases bits with h | h <;> simp [h]))
  refine ⟨c,by unfold pages.discard_chunks.CHUNK; exact run,?_⟩
  rw [v]
  rcases bits with h | h <;> simp [h,Std.Usize.size,Std.Usize.numBits]

/-- Adding a start to each offset gives pieces that meet end to end. -/
theorem tiled (start len c : Std.Usize) (cv : c.val = 2^25)
    (piece : Std.Usize → Span)
    (is : ∀ x : Std.Usize, x.val < len.val →
      (piece x).1.val = start.val + x.val ∧ (piece x).2.val = min (len.val - x.val) (2^25))
    (a : Nat) (le : a ≤ len.val) (xs : List Std.Usize) (h : Offsets c.val len.val a xs) :
    Tiles (start.val + len.val) (start.val + a) (xs.map piece) := by
  induction h with
  | nil done => rw [show _ = len.val from Nat.le_antisymm le done]; exact .nil
  | cons x rest more tail ih =>
    obtain ⟨p,q⟩ := is x more
    refine .cons _ _ p (by omega) (by omega) ?_
    have e : start.val + x.val + (piece x).2.val = start.val + min (x.val + c.val) len.val := by omega
    rw [e]
    exact ih (by omega)

theorem below {step len a : Nat} {xs : List Std.Usize} (h : Offsets step len a xs) :
    ∀ x ∈ xs, x.val < len := by
  induction h with
  | nil => simp
  | cons x rest more _ ih => intro y m; rcases List.mem_cons.mp m with rfl | m; exacts [more,ih y m]

abbrev pieces := IteratorMap (IteratorStepBy ranges)
  pages.discard_chunks.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize

/-- `discard_chunks` tiles its range, however long. -/
theorem split (r : Span) (fits : r.1.val + r.2.val ≤ Std.Usize.max) :
    ∃ m xs, pages.discard_chunks r = ok m ∧ pieces.Yields m xs ∧ Tiles (r.1.val + r.2.val) r.1.val xs := by
  obtain ⟨start,len⟩ := r
  obtain ⟨c,run,cv⟩ := size
  obtain ⟨xs,ys,o⟩ := stepped c 0#usize len (by omega) (by simp)
  have call : ∀ x : Std.Usize, ∃ p : Span, x.val < len.val →
      pages.discard_chunks.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize.call_mut (start,len) x =
        ok (p,(start,len)) ∧ p.1.val = start.val + x.val ∧ p.2.val = min (len.val - x.val) (2^25) := by
    intro x
    by_cases lt : x.val < len.val
    · obtain ⟨u,e1,e1',v1⟩ := Straight.plusSize start x (by dsimp only at fits; omega)
      obtain ⟨w,e2,e2',v2⟩ := Straight.minusSize len x (by omega)
      refine ⟨(u,core.cmp.impls.OrdUsize.min w c),fun _ => ⟨?_,v1,?_⟩⟩
      · unfold pages.discard_chunks.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize.call_mut
        first
        | change (do
            let i2 ← start + x
            let i3 ← len - x
            let i4 ← pages.discard_chunks.CHUNK
            let i5 ← lift (core.cmp.impls.OrdUsize.min i3 i4)
            ok (((i2,i5) : Span),((start,len) : Span))) = _
        | change (do
            let i2 ← lift (Std.Usize.wrapping_add start x)
            let i3 ← lift (Std.Usize.wrapping_sub len x)
            let i4 ← pages.discard_chunks.CHUNK
            let i5 ← lift (core.cmp.impls.OrdUsize.min i3 i4)
            ok (((i2,i5) : Span),((start,len) : Span))) = _
        simp only [e1,e1',e2,e2',run,bind_ok,bind_tc_ok,lift]
      · simp only [core.cmp.impls.OrdUsize.min]
        split <;> simp_all; omega
    · exact ⟨default,fun h => absurd h lt⟩
  choose piece is using call
  refine ⟨⟨⟨⟨0#usize,len⟩,c⟩,(start,len)⟩,xs.map piece,?_,
    ys.map _ _ piece (fun x m => (is x (below o x m)).1),?_⟩
  · have nz : c.val ≠ 0 := by omega
    unfold pages.discard_chunks
    simp only [run,bind_ok,bind_tc_ok,Iterator.step_by.trait_default,
      Iterator.step_by.default,nz,↓reduceIte,Iterator.map.default]
    rfl
  · exact tiled start len c cv piece (fun x h => (is x h).2) 0 (by omega) xs o

section flat
variable {I J A B U F : Type} {it : Iterator I A} {into : core.iter.traits.collect.IntoIterator U B J}
  {fn : core.ops.function.FnMut F A U}

theorem inner {o : Option I} {f : F} {j : J} {ys zs : List B} (h : into.iteratorInst.Yields j ys)
    (rest : (IteratorFlatMap it into fn).Yields ⟨o,f,none⟩ zs) :
    (IteratorFlatMap it into fn).Yields ⟨o,f,some j⟩ (ys ++ zs) := by
  induction h with
  | nil stop => exact rest.same (flatten.FlatMap.skipEmpty it into fn _ _ _ _ stop)
  | cons step _ ih => exact .cons (flatten.FlatMap.yieldItem it into fn _ _ _ _ _ step) ih

/-- `flat_map` concatenates what each item's iterator yields. -/
theorem flatMap (R : A → List B → Prop) (f : F) {i : I} {xs : List A} (h : it.Yields i xs)
    (each : ∀ x ∈ xs, ∃ u j ys, fn.call_mut f x = ok (u,f) ∧ into.into_iter u = ok j ∧
      into.iteratorInst.Yields j ys ∧ R x ys) :
    ∃ yss, List.Forall₂ R xs yss ∧ (IteratorFlatMap it into fn).Yields ⟨some i,f,none⟩ yss.flatten := by
  induction h with
  | nil stop => exact ⟨[],.nil,.nil (flatten.FlatMap.finish it into fn _ _ _ stop)⟩
  | cons step _ ih =>
    obtain ⟨u,j,ys,call,start,yields,r⟩ := each _ List.mem_cons_self
    obtain ⟨yss,all,rest⟩ := ih fun x m => each x (List.mem_cons_of_mem _ m)
    exact ⟨ys :: yss,.cons r all,
      (inner yields rest).same (flatten.FlatMap.mapNext it into fn _ _ _ _ _ _ _ step call start)⟩
end flat

#print axioms split

end AdviceChunks
