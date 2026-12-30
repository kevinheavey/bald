import MachoWordsJoined
import LoopRounds

/-! Options that make no difference to the output. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} [Ends I] (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

open Lean Parser.Tactic in
macro "setting_ran" "[" xs:simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨$(mkIdent `q),$(mkIdent `e),$(mkIdent `yes),$(mkIdent `no)⟩ :=
    ran_setting $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (by decide) (by decide) $(mkIdent `run)
  unfold bald_args_macho_settings.setting.take bald_args_macho_switches.take at $(mkIdent `e):ident
  simp [↓eq_bind,↓branch_ok,↓branch_err,LiteralText.toStr_inj,$xs,*] at $(mkIdent `e):ident))

open Lean Parser.Tactic in
macro "shared_ran" : tactic => `(tactic| (
  word_is $(mkIdent `t)
  obtain ⟨$(mkIdent `q),$(mkIdent `e),$(mkIdent `yes),$(mkIdent `no)⟩ :=
    ran_shared $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) $(mkIdent `run)
  unfold shared at $(mkIdent `e):ident
  simp [↓eq_bind,↓branch_ok,↓branch_err,LiteralText.toStr_inj] at $(mkIdent `e):ident))

theorem ignored_labels (h) : ∃ w, bald_args_macho.option_policy.ignored (toStr "-no_eh_labels" h) = ok (some (0#usize,w)) := by
  unfold bald_args_macho.option_policy.ignored
  walk []

theorem none_left (a : Str) : bald_args_macho_settings.setting.leave_out it 0#usize a i = ok (.Ok (),i) := by
  unfold bald_args_macho_settings.setting.leave_out bald_args_macho_settings.setting.leave_out_loop
  rw [LoopRounds.last (y := (.Ok (),i)) (by simp only [bald_args_macho_settings.setting.leave_out_loop.body,LoopRounds.noNumber _ _ (Nat.lt_irrefl _),bind_ok,bind_tc_ok]; rfl)]

theorem quiet_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {w : String} (k : w ∈ MachoLink.Options.quiet) {a : Str} (t : Text a w)
    {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 o ws r := by
  simp only [MachoLink.Options.quiet,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · shared_ran
    pushing
    exact .inl ⟨rfl,{ M with },c⟩
  · word_is t
    setting_ran []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · shared_ran
    pushing
    exact .inl ⟨rfl,{ M with },c⟩
  · word_is t
    setting_ran []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · word_is t
    setting_ran []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · obtain ⟨w,label⟩ := ignored_labels (small (by decide +kernel))
    have old := minimum_skips a (t.not (by decide))
    word_is t
    setting_ran [label,old,none_left]
    peel e with e1 f1
    peel e with e2 f2
    peel e with e3 f3
    peel e with e4 f4
    peel e with e5 f5
    peel e with e6 f6
    settling
    exact .inl ⟨rfl,{ M with },c⟩
  · word_is t
    setting_ran []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · word_is t
    setting_ran []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · word_is t
    setting_ran []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  all_goals
    have free := ignored_skips a (t.not (by decide))
    have old := minimum_skips a (t.not (by decide))
    word_is t
    setting_ran [free,old,bald_args_macho.option_policy.NegatableRefusals.take,M.syntax_]
    settled
    exact .inl ⟨rfl,{ M with syntax_ := rfl },c⟩
#print axioms quiet_word
end bald_args_macho_words
