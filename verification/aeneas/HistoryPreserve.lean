import HistorySlices
import HistoryTemplate

/-! The actual early-returning `for` loop checks both exterior ranges.
The two file lengths need not agree and neither range has to be nonempty. -/
open Aeneas Aeneas.Std Result history
namespace Evidence

private theorem different (old : Option Octets) (now : Octets) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption
      (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      old (some now) = ok (decide (old.map Slice.val ≠ some now.val)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [compared]
  simp

private theorem one (s t : Octets) (r : Span) (rs : List Span) :
    tls.preserved_loop.body s t ⟨r::rs⟩ ⦃ step =>
      (step = .cont ⟨rs⟩ ∧ Matches s t r) ∨
        (∃ code, step = .done (.Err code) ∧ ¬Matches s t r) ⦄ := by
  simp only [tls.preserved_loop.body,core.array.iter.IntoIter.next,bind_ok,uncurry,
    core.ops.range.CloneRange.clone_usize]
  rcases get s r with ⟨hx,invalid⟩ | ⟨x,hx,sx,xval⟩ <;> unfold readRange at hx
  · rw [hx]
    simp [Matches,invalid,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [hx]
  simp only [core.option.Option.ok_or,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases get t r with ⟨hy,invalid⟩ | ⟨y,hy,ty,yval⟩ <;> unfold readRange at hy
  · rw [hy]
    simp [different,Matches,invalid]
  rw [hy]
  have eq := sameRange s t r x y sx ty xval yval
  simp [different,eq]
  split <;> simp_all

theorem ranges (s t : Octets) (rs : List Span) :
    tls.preserved_loop ⟨rs⟩ s t ⦃ outcome =>
      outcome = .Ok () ↔ ∀ r ∈ rs, Matches s t r ⦄ := by
  unfold tls.preserved_loop
  induction rs with
  | nil =>
    rw [loop.eq_def]
    simp [tls.preserved_loop.body,core.array.iter.IntoIter.next]
  | cons r rs ih =>
    rw [loop.eq_def]
    apply WP.spec_bind (one _ _ _ _)
    rintro step (⟨rfl,good⟩ | ⟨code,rfl,bad⟩)
    · simpa [good] using ih
    · simp [bad]

def Kept (s t : Octets) (p : Segment) (u : Section) : Prop :=
  let a := p.offset.val
  let b := a + p.filesz.val
  let first := u.offset.val
  let last := first + u.size.val
  Template p u ∧ b ≤ s.val.length ∧ b ≤ t.val.length ∧
    ∀ i : Nat, a ≤ i → i < b → (first ≤ i ∧ i < last) ∨ s.val[i]? = t.val[i]?

theorem preserved (s t : Octets) (p : Segment) (u : Section) :
    tls.preserved s t p u ⦃ outcome => outcome = .Ok () ↔ Kept s t p u ⦄ := by
  unfold tls.preserved
  apply WP.spec_bind (outside p u)
  rintro (_ | pair) cert
  · simp [ExactPair] at cert
    simp [Kept,cert,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨valid,left,right,components,⟨a,b,_⟩,⟨c,d,_⟩⟩ := cert
  simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.array.iter.IntoIter.into_iter,components]
  apply WP.spec_mono (ranges _ _ _)
  intro out h
  simp only [h,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    Matches,Within,Agree,a,b,c,d,Kept]
  unfold Template at valid
  constructor
  · rintro ⟨⟨_,_,before⟩,⟨⟨_,room⟩,⟨_,old⟩,after⟩⟩
    refine ⟨valid,room,old,?_⟩
    intro i lo hi
    by_cases pre : i < u.offset.val
    · exact .inr (before i lo pre)
    by_cases post : u.offset.val + u.size.val ≤ i
    · exact .inr (after i post hi)
    exact .inl (by omega)
  · rintro ⟨_,room,old,ok⟩
    exact ⟨⟨by omega,by omega,fun i lo hi => (ok i lo (by omega)).resolve_left (by omega)⟩,
      ⟨by omega,by omega,fun i lo hi => (ok i (by omega) hi).resolve_left (by omega)⟩⟩

#print axioms ranges
#print axioms preserved
end Evidence
