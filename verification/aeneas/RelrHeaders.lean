import RelrFields

/-! Read the ELF64 program-header array from the file. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode core.iter.traits.iterator core.iter.range

def phoff (s : Slice Std.U8) := field s 32 8
def phnum (s : Slice Std.U8) := field s 56 2
def programs (s : Slice Std.U8) :=
  (List.range' 0 (phnum s)).map fun i => segment s (phoff s + i * 56)

def HeaderRoom (s : Slice Std.U8) : Prop :=
  64 ≤ s.val.length ∧ phoff s + phnum s * 56 ≤ s.val.length

private abbrev callback := headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment

theorem headerEntry (s : Slice Std.U8) (base i : Std.Usize)
    (room : base.val + i.val * 56 + 56 ≤ s.val.length) :
    headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment.call_mut (s, base) i =
      ok (some (segment s (base.val + i.val * 56)), (s, base)) := by
  have mx := s.property
  have mul := Std.Usize.checked_mul_bv_spec i 56#usize
  cases eq : Std.Usize.checked_mul i 56#usize with
  | none => rw [eq] at mul; simp at mul; omega
  | some delta =>
    rw [eq] at mul
    have d : delta.val = i.val * 56 := by simpa using mul.2.1
    have add := Std.Usize.checked_add_bv_spec base delta
    cases h : Std.Usize.checked_add base delta with
    | none => rw [h] at add; simp at add; omega
    | some p =>
      rw [h] at add
      have e : p.val = base.val + delta.val := add.2.1
      have read := segmentRead s p (by omega)
      simp [headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment.call_mut,
        SEGMENT_SIZE, lift, eq, h, core.option.Try.branch, read, e, d]
      rfl

private abbrev rangeIt := IteratorRange StepUsize

theorem nextIndex (i n : Std.Usize) (lt : i.val < n.val) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next StepUsize ⟨i, n⟩ = ok (some i, ⟨j, n⟩) := by
  have max := UScalar.hmax n
  have h : i.val < UScalar.max .Usize := by scalar_tac
  simp [core.iter.range.IteratorRange.next, UScalarStep, core.cmp.impls.PartialOrdUsize.lt,
    UScalarStep.forward_checked, lt, h]

theorem endIndex (n : Std.Usize) :
    core.iter.range.IteratorRange.next StepUsize ⟨n, n⟩ = ok (none, ⟨n, n⟩) := by
  simp [core.iter.range.IteratorRange.next, UScalarStep, core.cmp.impls.PartialOrdUsize.lt]

theorem mappedIndex {T C : Type} (fn : core.ops.function.FnMut C Std.Usize T)
    (f : C) (i n j : Std.Usize) (out : T)
    (step : core.iter.range.IteratorRange.next StepUsize ⟨i, n⟩ = ok (some i, ⟨j, n⟩))
    (call : fn.call_mut f i = ok (out, f)) :
    (IteratorMap rangeIt fn).next ⟨⟨i, n⟩, f⟩ = ok (some out, ⟨⟨j, n⟩, f⟩) := by
  simp [core.iter.adapters.map.Map.next, step, call]

/-- Both program headers and RELA records use a range mapped to optional
records, then collect into Option<Vec<_>>. Every in-range read must succeed. -/
theorem gatherSome {T C : Type} (fn : core.ops.function.FnMut C Std.Usize (Option T))
    (f : C) (get : Nat → T) (n : Std.Usize)
    (valid : ∀ j : Std.Usize, j.val < n.val → fn.call_mut f j = ok (some (get j.val), f))
    (i : Std.Usize) (k : Nat) (acc : List T) (eq : i.val + k = n.val) (len : acc.length = i.val) :
    ∃ v, core.option.collectVec (IteratorMap rangeIt fn) ⟨⟨i, n⟩, f⟩ acc = ok (some v) ∧
      v.val = acc.reverse ++ (List.range' i.val k).map get := by
  induction k generalizing i acc with
  | zero =>
    have same : i = n := UScalar.val_eq_imp _ _ (by omega)
    subst i
    have size : acc.reverse.length ≤ Std.Usize.max := by simp [len]; scalar_tac
    refine ⟨.from acc.reverse size, ?_, by simp⟩
    rw [core.option.collectVec.eq_1]
    simp [IteratorMap, core.iter.adapters.map.Map.next, endIndex, show acc.length ≤ Std.Usize.max by simpa using size]
  | succ k ih =>
    obtain ⟨j, hj, step⟩ := nextIndex i n (by omega)
    have read := valid i (by omega)
    obtain ⟨v, run, vals⟩ := ih j (get i.val :: acc)
      (by omega) (by simp [len, hj])
    refine ⟨v, ?_, by simp [vals, hj, List.range']⟩
    rw [core.option.collectVec.eq_1]
    rw [mappedIndex fn f i n j _ step read, bind_ok]
    exact run

theorem readHeaders (s : Slice Std.U8) (room : HeaderRoom s) :
    headers s ⦃ r => ∃ v, r = some v ∧ v.val = programs s ⦄ := by
  rcases room with ⟨eh, ph⟩
  have max := s.property
  obtain ⟨base, rb, vb⟩ := read64 s 32#usize (by simp; omega)
  obtain ⟨count, rc, vc⟩ := read16 s 56#usize (by simp; omega)
  change base.val = phoff s at vb
  change count.val = phnum s at vc
  simp only [headers, rb, rc, bind_ok, core.option.Try.branch, lift]
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec base)
  rintro r ⟨good, _⟩
  obtain ⟨b, rfl, hb⟩ := good (by omega)
  let n := core.convert.num.FromUsizeU16.from count
  have hn : n.val = phnum s := by simp [n, vc]
  obtain ⟨v, run, vals⟩ := gatherSome callback (s, b) (fun i => segment s (b.val + i * 56)) n
    (fun i hi => headerEntry s b i (by omega)) 0#usize n.val [] (by simp) (by simp)
  simp only [core.result.Result.ok, bind_ok,
    Iterator.map.default, Iterator.collect.default, core.option.FromIteratorOptionVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  rw [run]
  simp [vals, programs, hn, hb, vb]
end Relr.Extracted.Reader
