import MachoWordsHandlers

/-! Options with one argument that Bald keeps as it is. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

/-- The options that this proves. The proofs about files, numbers and platforms are elsewhere. -/
def kept : List String := ["-syslibroot","-L","-F","-o","-bundle_loader","-dylib_install_name","-install_name","-client_name","-rpath","-u","-U","-e"]

open Lean Parser.Tactic in
/-- Run `setting::take` on an option with one argument. -/
macro "setting_run" "[" xs:simpLemma,* "]" : tactic => `(tactic| (
  word_is $(mkIdent `t)
  obtain ⟨$(mkIdent `q),$(mkIdent `e),$(mkIdent `yes),$(mkIdent `no)⟩ :=
    ran_setting $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (by decide) (by decide) $(mkIdent `run)
  unfold bald_args_parse_macho.setting.take bald_args_macho_switches.take at $(mkIdent `e):ident
  simp [↓eq_bind,↓branch_ok,↓branch_err,LiteralText.toStr_inj,taken $(mkIdent `it) $(mkIdent `i) $(mkIdent `n),$xs,*] at $(mkIdent `e):ident))

open Lean Parser.Tactic in
macro "shared_run" "[" xs:simpLemma,* "]" : tactic => `(tactic| (
  word_is $(mkIdent `t)
  obtain ⟨$(mkIdent `q),$(mkIdent `e),$(mkIdent `yes),$(mkIdent `no)⟩ :=
    ran_shared $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) $(mkIdent `run)
  unfold shared at $(mkIdent `e):ident
  simp [↓eq_bind,↓branch_ok,↓branch_err,LiteralText.toStr_inj,taken $(mkIdent `it) $(mkIdent `i) $(mkIdent `n),$xs,*] at $(mkIdent `e):ident))

open Lean in
/-- The handler is done. -/
macro "settled" : tactic => `(tactic| (rw [← $(mkIdent `e)] at $(mkIdent `yes):ident; rw [$(mkIdent `yes) rfl]))

open Lean in
/-- The handler adds to one list. -/
macro "pushing" : tactic => `(tactic| (
  peel $(mkIdent `e) with $(mkIdent `v') $(mkIdent `p)
  rw [← given $(mkIdent `e)] at $(mkIdent `yes):ident
  rw [$(mkIdent `yes) rfl]))

open Lean in
macro "settling" : tactic => `(tactic| (rw [← given $(mkIdent `e)] at $(mkIdent `yes):ident; rw [$(mkIdent `yes) rfl]))

theorem needed {b : Bool} {e : String} {α : Type} {x : CoreLink.Result α} {y : α} (h : (do CoreLink.require b e; x) = .ok y) : b = true ∧ x = .ok y := by
  cases b with
  | true => exact ⟨rfl,h⟩
  | false => cases h

theorem kept_ok {m0 : MachoArgs (σ := σ)} {o o' : MachoLink.Options} (M : Means m0 s o) {w x : String} {f : MachoLink.Options → String → CoreLink.Result MachoLink.Options}
    (k : (w,f) ∈ MachoLink.Options.values) (into : w ∈ kept) (v : f o x = .ok o') {a : Str} (t : Text a w) {ws : List String} (c : Sees it i (x::ws)) {r : Out σ I}
    (run : s.on it a i d = ok r) : Reads it m0 o' ws r := by
  obtain ⟨b,j,n,u,c⟩ := c
  simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at into
  rcases into with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [MachoLink.Options.values,List.mem_cons,Prod.mk.injEq,String.reduceEq,false_and,false_or,or_false,true_and,List.not_mem_nil] at k <;> subst k
  · cases v
    setting_run [u.path]
    pushing
    exact .inl ⟨rfl,{ M with roots := by simp only [Out.state,pushed p,M.roots,List.map_append,List.map_cons,List.map_nil] },c⟩
  · cases v
    shared_run [u.path]
    pushing
    exact .inl ⟨rfl,{ M with libraries := by simp only [Out.state,pushed p,M.libraries,List.map_append,List.map_cons,List.map_nil] },c⟩
  · cases v
    shared_run []
    peel e with z ze
    obtain ⟨v',p,q1,q2⟩ := frameworks_ok u ze
    settling
    rw [q1]
    exact .inl ⟨rfl,{ M with frameworks := by simp only [Out.state,p,M.frameworks,List.map_append,List.map_cons,List.map_nil], wanted := q2 ▸ M.wanted },c⟩
  · obtain ⟨full,v⟩ := needed v
    cases v
    shared_run [u.path,u.full (by simpa using full)]
    settled
    exact .inl ⟨rfl,{ M with output := rfl },c⟩
  · cases v
    setting_run [u.path]
    settled
    exact .inl ⟨rfl,{ M with loader := rfl },c⟩
  · cases v
    setting_run [u.owned]
    settled
    exact .inl ⟨rfl,{ M with install := rfl },c⟩
  · cases v
    setting_run [u.owned]
    settled
    exact .inl ⟨rfl,{ M with install := rfl },c⟩
  · cases v
    setting_run [u.owned]
    settled
    exact .inl ⟨rfl,{ M with client := rfl },c⟩
  · cases v
    setting_run [u.owned]
    pushing
    exact .inl ⟨rfl,{ M with runpaths := by simp only [Out.state,pushed p,M.runpaths] },c⟩
  · cases v
    shared_run []
    peel e with z ze
    pushing
    refine .inl ⟨rfl,{ M with wanted := ?_ },c⟩
    simp only [Out.state,pushed p]
    exact List.rel_append M.wanted (.cons ⟨b,x,ze,u,rfl⟩ .nil)
  · cases v
    setting_run [u.owned]
    pushing
    exact .inl ⟨rfl,{ M with dynamic := by simp only [Out.state,pushed p,← M.dynamic,List.map_append,List.map_cons,List.map_nil] },c⟩
  · obtain ⟨full,v⟩ := needed v
    cases v
    shared_run [u.full (by simpa using full),bald_args_common.EntryPoint.set_explicit,core.convert.IntoFrom.into,show alloc.string.String.Insts.CoreConvertFromShared0Str.from b = ok x from u]
    settled
    exact .inl ⟨rfl,{ M with entry := rfl },c⟩
end bald_args_macho_words
