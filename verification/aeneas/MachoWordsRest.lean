import MachoWordsRead
import MachoWordsFlags

/-! The other options: those with two or three arguments, those that change nothing, and those for libraries. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

theorem platform_word {m0 : MachoArgs (σ := σ)} {o o' : MachoLink.Options} (M : Means m0 s o) {called low sdk : String} {p : MachoLink.Platform}
    (h : MachoLink.Options.readPlatform called low sdk = .ok p) (v : o.target p true = .ok o') {a : Str} (t : Text a "-platform_version") {ws : List String}
    (c : Sees it i (called::low::sdk::ws)) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 o' ws r := by
  obtain ⟨b1,j1,n1,u1,b2,j2,n2,u2,b3,j3,n3,u3,c⟩ := c
  unfold MachoLink.Options.readPlatform at h
  obtain ⟨id,h0,h⟩ := reads h
  obtain ⟨l,h2,h⟩ := reads h
  obtain ⟨k,h3,h⟩ := reads h
  cases h
  obtain ⟨low',e1,e2⟩ := deployment u2 h2
  obtain ⟨sdk',e3,e4⟩ := deployment u3 h3
  have id_ok : ∃ r, bald_args_values.macho.parse_macho_platform b1 = ok r ∧ ∀ m, r = .Ok m → m.val = id := by
    obtain ⟨b',f1,f2⟩ := asBytes b1
    obtain ⟨r,run,rv⟩ := platform_ok (f2.trans (text_iff.mp u1)) h0
    simp only [bald_args_values.macho.parse_macho_platform,f1,run,bind_ok,bind_tc_ok]
    cases r with
    | some m => exact ⟨.Ok m,by simp [core.option.Option.ok_or_else],fun _ e => by cases e; exact rv m rfl⟩
    | none =>
      refine ⟨.Err (),?_,fun _ e => by cases e⟩
      simp [core.option.Option.ok_or_else,bald_args_values.macho.parse_macho_platform.closure.Insts.CoreOpsFunctionFnOnceTupleError,
        bald_args_values.macho.parse_macho_platform.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once,core.fmt.rt.Argument.new_debug,core.fmt.Arguments.new,
        anyhow.__private.must_use,bald_error.implementation.message]
      trace_state
      sorry
  obtain ⟨q',f1,f2⟩ := id_ok
  have n := n1
  setting_run [taken it j1 n2,taken it j2 n3,f1,e1,e3,core.result.Result.map_err]
  cases q' with
  | Err z =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
    exact .inr ⟨_,no _ (by rw [← e])⟩
  | Ok number =>
    obtain ⟨q',g1,g2,rfl⟩ := platform_exact (m := { s.macho with ld64_syntax := true }) (id := number) (low := low') (sdk := sdk') M.platform v (f2 _ rfl) e2 e4
    simp [core.result.Result.Insts.CoreOpsTry.branch,g1] at e
    settled
    exact .inl ⟨rfl,{ M with platform := g2, syntax_ := rfl },c⟩

theorem alias_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {target other : String} {a : Str} (t : Text a "-alias") {ws : List String}
    (c : Sees it i (target::other::ws)) {r : Out σ I} (run : s.on it a i d = ok r) :
    Reads it m0 { o with aliases := o.aliases ++ [(CoreLink.named target,CoreLink.named other)] } ws r := by
  obtain ⟨b1,j1,n1,u1,b2,j2,n2,u2,c⟩ := c
  have n := n1
  setting_run [u1.owned,taken it j1 n2,u2.owned]
  pushing
  exact .inl ⟨rfl,{ M with aliases := by simp only [Out.state,pushed p,List.map_append,List.map_cons,List.map_nil,M.aliases] },c⟩

/-- Options whose argument makes no difference. -/
theorem pair_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {w x : String} (k : w ∈ MachoLink.Options.quietPair) {a : Str} (t : Text a w)
    {ws : List String} (c : Sees it i (x::ws)) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 o ws r := by
  obtain ⟨b,j,n,u,c⟩ := c
  simp only [MachoLink.Options.quietPair,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl
  · shared_run []
    peel e with y ye
    obtain ⟨y1,y2,y3⟩ := y
    cases y1 with
    | Ok z =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with },c⟩
    | Err z =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
  · setting_run []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · setting_run [u.owned]
    pushing
    exact .inl ⟨rfl,{ M with },c⟩

end bald_args_macho_words
