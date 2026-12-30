import MachoWordsHandlers

/-! Options without an argument. -/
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
macro "output_to" w:str : tactic => `(tactic| (
  word_is $(mkIdent `t)
  obtain ⟨$(mkIdent `n),e,$(mkIdent `q)⟩ := set_mode ($(mkIdent `s).common.mode) (decide ($w ≠ "-execute"))
  simp only [ne_eq,String.reduceEq,not_true_eq_false,not_false_eq_true,decide_true,decide_false] at e
  rw [word_setting $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (by decide) (by decide) (i' := $(mkIdent `i))
    (c := { $(mkIdent `s).common with mode := $(mkIdent `n) })
    (m := { $(mkIdent `s).macho with bundle := decide ($w = "-bundle"), static_executable := $(mkIdent `s).macho.static_executable && decide ($w = "-execute"), output_option := some (toStr $w) })
    (by unfold bald_args_macho_settings.setting.take bald_args_macho_switches.take; walk [bald_args_macho_settings.setting.output,e])] at $(mkIdent `run):ident
  rw [← given $(mkIdent `run)]))

theorem flag_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {w : String} {f : MachoLink.Options → MachoLink.Options}
    (k : (w,f) ∈ MachoLink.Options.flags) {a : Str} (t : Text a w) {ws : List String} (c : Sees it i ws) {r : Out σ I}
    (run : s.on it a i d = ok r) : Reads it m0 (f o) ws r := by
  simp only [MachoLink.Options.flags,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at k
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · setting_to { s.macho with no_default_search := true }
    exact .inl ⟨rfl,{ M with bare := rfl },c⟩
  · output_to "-execute"
    exact .inl ⟨rfl,{ M with rest := M.rest, kind := ⟨by simp only [kind,Out.state,q]; rfl,by rw [Out.state,q],by simp [Out.state],by simp [Out.state,M.kind.2.2.2]⟩ },c⟩
  · output_to "-dylib"
    exact .inl ⟨rfl,{ M with rest := M.rest, kind := ⟨by simp only [kind,Out.state,q]; rfl,by rw [Out.state,q],by simp [Out.state,q],by simp [Out.state,M.kind.2.2.2]⟩ },c⟩
  · output_to "-bundle"
    exact .inl ⟨rfl,{ M with rest := M.rest, kind := ⟨by simp only [kind,Out.state,q]; rfl,by rw [Out.state,q],by simp [Out.state,q],by simp [Out.state,M.kind.2.2.2]⟩ },c⟩
  · library_to { s.macho with all_load := true }
    exact .inl ⟨rfl,{ M with all := rfl },c⟩
  · setting_to { s.macho with all_load := false }
    exact .inl ⟨rfl,{ M with all := rfl },c⟩
  · setting_to { s.macho with dead_strip := true }
    exact .inl ⟨rfl,{ M with collect := rfl },c⟩
  · setting_to { s.macho with dead_strip_dylibs := true }
    exact .inl ⟨rfl,{ M with collectLibraries := rfl },c⟩
  · shared_to { s.common with args.strip_debug := true }
    exact .inl ⟨rfl,{ M with stripDebug := rfl },c⟩
  · shared_to { s.common with args.discard_locals := true }
    exact .inl ⟨rfl,{ M with stripLocals := rfl },c⟩
  · setting_to { s.macho with headerpad_max := true }
    exact .inl ⟨rfl,{ M with longNames := rfl },c⟩
  · setting_to { s.macho with fixup_chains := some true }
    exact .inl ⟨rfl,{ M with chains := rfl },c⟩
  · setting_to { s.macho with fixup_chains := some false }
    exact .inl ⟨rfl,{ M with chains := rfl },c⟩
  · setting_to { s.macho with no_adhoc_codesign := some false }
    exact .inl ⟨rfl,{ M with signed := rfl },c⟩
  · setting_to { s.macho with no_adhoc_codesign := some true }
    exact .inl ⟨rfl,{ M with signed := rfl },c⟩
  · setting_to { s.macho with dead_strippable_dylib := true }
    exact .inl ⟨rfl,{ M with strippable := rfl },c⟩
  · setting_to { s.macho with export_dynamic := true }
    exact .inl ⟨rfl,{ M with offering := rfl },c⟩
  · word_is t
    rw [word_library it i d s t (option (by decide +kernel)) (by decide) (by decide) (by decide) (objc _ _ _) (i' := i) (j := s.input) (m := { s.macho with objc_load := true })
      (by unfold bald_args_macho_settings.library.take; walk [])] at run
    rw [← given run]
    exact .inl ⟨rfl,{ M with objc := rfl },c⟩
  · setting_to { s.macho with force_load_swift_libs := true }
    exact .inl ⟨rfl,{ M with swift := rfl },c⟩
  · setting_to { s.macho with no_implicit_dylibs := true }
    exact .inl ⟨rfl,{ M with umbrellas := rfl },c⟩
  · setting_to { s.macho with objc_stubs_small := true }
    exact .inl ⟨rfl,{ M with smallStubs := rfl },c⟩
  · setting_to { s.macho with objc_stubs_small := false }
    exact .inl ⟨rfl,{ M with smallStubs := rfl },c⟩
  · setting_to { s.macho with search_dylibs_first := true }
    exact .inl ⟨rfl,{ M with dylibsFirst := rfl },c⟩
  · setting_to { s.macho with search_dylibs_first := false }
    exact .inl ⟨rfl,{ M with dylibsFirst := rfl },c⟩
#print axioms flag_ok
end bald_args_macho_words
