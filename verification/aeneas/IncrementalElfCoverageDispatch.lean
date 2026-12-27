import IncrementalElfCoverageInputs

/-! Specialize the replacement entry point to a changed verdict, retaining the
identity of the builder for the path-copy contract. -/
open Aeneas Aeneas.Std Result ParseRun
open bald_fast_relink_cache
namespace IncrementalElfCoverage

variable {σ : Type} [Foreign σ] [Calls σ]

theorem dispatch {par cache direct changes}
    (run : replace_relink par cache direct = ok (.Changed changes)) :
    ∃ loaded command inputs reads build,
      RelinkCalls.Read cache direct loaded command inputs ∧
      bald_fast_relink_inspect.new_bytes = ok build ∧
      prove_inputs par cache loaded inputs reads false build = ok (.Ok (changes.cache,changes.files)) := by
  unfold replace_relink at run
  peel run with told noting
  peel run with noted lent
  peel run with reads allowed
  unfold foreign_relink_within at run
  peel run with build made
  obtain ⟨⟨r,slot⟩,proving,run⟩ := ParseRun.bind_ok.mp run
  cases r with
  | Err => simp at run
  | Ok pair =>
  obtain ⟨plan,files⟩ := pair
  cases RelinkCalls.handed run
  unfold prove at proving
  peel proving with o loaded_
  cases o with
  | none =>
    dsimp only at proving
    peel proving with b asked
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested proving <;> simp at h
  | some loaded =>
  dsimp only at proving
  peel proving with o1 now_
  peel proving with r1 supplied
  peel proving with flow going
  obtain ⟨now,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    peel proving with residual left
    cases ParseRun.same proving
    obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
    simp at left
  cases ParseRun.supplied supplied
  dsimp only at proving
  peel proving with recorded recorded_
  peel proving with strict strict_
  peel proving with rename rename_
  peel proving with r2 checked
  peel proving with flow going
  obtain ⟨command,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    peel proving with residual left
    cases ParseRun.same proving
    obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
    simp at left
  dsimp only at proving
  peel proving with region entered
  peel proving with empty asked
  obtain ⟨_,proving⟩ | ⟨_,proving⟩ := tested proving
  · simp at proving
  peel proving with root rooted
  peel proving with o3 decoded
  peel proving with r3 supplied
  peel proving with flow going
  obtain ⟨inputs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    peel proving with residual left
    cases ParseRun.same proving
    obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
    simp at left
  cases ParseRun.supplied supplied
  dsimp only at proving
  peel proving with s inner
  cases s with
  | Err => simp at proving
  | Ok proved =>
    cases ParseRun.same proving
    exact ⟨loaded,command,inputs,_,build,
      ⟨loaded_,⟨now,recorded,strict,rename,now_,recorded_,strict_,rename_,checked⟩,root,rooted,decoded⟩,made,inner⟩

#print axioms dispatch
end IncrementalElfCoverage
