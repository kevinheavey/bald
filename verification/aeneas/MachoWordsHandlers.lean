import MachoWordsText

/-! How Bald reads one word, once it is known which handler takes it. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
open bald_args_parse_macho.dylib_versions (DylibVersions)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

/-- The words that an iterator still gives. -/
def Sees {I : Type} (it : core.iter.traits.iterator.Iterator I Str) : I → List String → Prop
  | i, [] => ∃ j, it.next i = ok (none,j)
  | i, w::ws => ∃ a j, it.next i = ok (some a,j) ∧ Text a w ∧ Sees it j ws

abbrev Out (σ : Type) [Foreign σ] (I : Type) :=
  core.result.Result Bool anyhow.Error × InputState × CommonState (σ := σ) × DylibVersions × I × ElfLinkState (σ := σ) × ElfDynamicState (σ := σ) × MachoArgs (σ := σ)

def Out.state {I : Type} (r : Out σ I) : State σ := ⟨r.2.1,r.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2,r.2.2.2.1⟩

/-- Bald read an option as the Lean linker does, or refuses it. -/
def Reads {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (m : MachoArgs (σ := σ)) (o : MachoLink.Options) (ws : List String) (r : Out σ I) : Prop :=
  r.1 = .Ok true ∧ Means m r.state o ∧ Sees it r.2.2.2.2.1 ws ∨ ∃ e, r.1 = .Err e

abbrev State.on {I : Type} (s : State σ) (it : core.iter.traits.iterator.Iterator I Str) (a : Str) (i : I)
    (d : bald_args_diagnostics.Diagnostics (σ := σ)) : Result (Out σ I) := word it a i d s.input s.common s.link s.dynamic s.macho s.versions

theorem given {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem small {w : String} (h : w.toByteArray.size ≤ 64) : w.toByteArray.size ≤ U32.max := h.trans (by rw [U32.max_eq]; omega)

variable {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

/-- A word that starts with a dash and goes on. -/
def Option_ (w : String) : Prop := ∃ x, x ≠ "" ∧ w = "-" ++ x

theorem option {w : String} (h : ("-".toList.isPrefixOf w.toList && decide (w ≠ "-")) = true) : Option_ w := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨x,e⟩ := List.isPrefixOf_iff_prefix.mp h.1
  have e : w = "-" ++ String.ofList x := by
    apply String.toList_inj.mp
    simpa using e.symm
  exact ⟨_,fun k => h.2 (by rw [e,k]; rfl),e⟩

theorem dashed {a : Str} {x : String} (t : Text a ("-" ++ x)) (n : x ≠ "") :
    core.str.Str.is_empty a = ok false ∧ core.str.traits.PartialEqStr.eq a (toStr "-") = ok false ∧
      core.str.Str.starts_with core.str.pattern.PatternChar a '-' = ok true := by
  have v : Slice.val a = 45#u8 :: bytes x := by
    rw [text_iff.mp t,bytes_append]
    rfl
  refine ⟨?_,?_,?_⟩
  · simp [core.str.Str.is_empty,v]
  · simp only [core.str.traits.PartialEqStr.eq,ok.injEq,decide_eq_false_iff_not]
    intro e
    refine n (bytes_inj ?_)
    have := congrArg Slice.val e
    rw [v,toStr_bytes] at this
    exact (List.cons.inj this).2
  · rw [CliText.startsChar]
    have : core.str.pattern.character '-' = [45#u8] := by decide +kernel
    simp [this,CliText.bytes,v]

theorem word_setting {a : Str} {w : String} (t : Text a w) (e : Option_ w) (h : w ∉ sharedNames) (k : w ∉ versionNames)
    {i' : I} {c : CommonState (σ := σ)} {m : MachoArgs (σ := σ)} (run : bald_args_parse_macho.setting.take it a i s.common s.macho = ok (.Ok true,i',c,m)) :
    s.on it a i d = ok (.Ok true,s.input,c,s.versions,i',s.link,s.dynamic,m) := by
  obtain ⟨x,n,e⟩ := e
  obtain ⟨p,q,r⟩ := dashed (e ▸ t) n
  simp only [State.on,word]
  simp only [p,q,r,bind_ok,bind_tc_ok,shared_skips it i a d s (t.not h),versions_skip it i a s.versions (t.not k),run]
  simp [core.result.Result.Insts.CoreOpsTry.branch,versions_skip it i a s.versions (t.not k),run]

theorem word_shared {a : Str} {w : String} (t : Text a w) (e : Option_ w) {s' : State σ} {i' : I}
    (run : shared it a i d s.input s.common s.link s.dynamic s.macho = ok (.Ok true,s'.input,s'.common,i',s'.link,s'.dynamic,s'.macho)) :
    s.on it a i d = ok (.Ok true,s'.input,s'.common,s.versions,i',s'.link,s'.dynamic,s'.macho) := by
  obtain ⟨x,n,e⟩ := e
  obtain ⟨p,q,r⟩ := dashed (e ▸ t) n
  simp only [State.on,word]
  simp only [p,q,r,bind_ok,bind_tc_ok,run]
  simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem word_library {a : Str} {w : String} (t : Text a w) (e : Option_ w) (h : w ∉ sharedNames) (k : w ∉ versionNames)
    (l : w ∉ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames)
    (no : bald_args_parse_macho.setting.optimize a s.common s.macho = ok (false,s.macho))
    {i' : I} {j : InputState} {m : MachoArgs (σ := σ)} (run : bald_args_parse_macho.library.take it a i s.input s.macho = ok (.Ok true,j,i',m)) :
    s.on it a i d = ok (.Ok true,j,s.common,s.versions,i',s.link,s.dynamic,m) := by
  obtain ⟨x,n,e⟩ := e
  obtain ⟨p,q,r⟩ := dashed (e ▸ t) n
  simp only [State.on,word]
  simp only [p,q,r,bind_ok,bind_tc_ok,shared_skips it i a d s (t.not h),versions_skip it i a s.versions (t.not k),
    setting_skips it i a s.common s.macho (t.not l),no,run]
  simp [core.result.Result.Insts.CoreOpsTry.branch,versions_skip it i a s.versions (t.not k),setting_skips it i a s.common s.macho (t.not l),no,run]

/-- The word is this literal. -/
macro "word_is" t:ident : tactic => `(tactic| (have is := ($t).lit (small (by decide +kernel)); subst is))

theorem optimize_skips {a : Str} {w x q : String} (t : Text a w) (e : w = q ++ x) (h : (bytes "-O").isPrefixOf (bytes q) = false) (l : (bytes "-O").length ≤ (bytes q).length)
    (c : CommonState (σ := σ)) (m : MachoArgs (σ := σ)) : bald_args_parse_macho.setting.optimize a c m = ok (false,m) := by
  unfold bald_args_parse_macho.setting.optimize
  rw [uncut t e h l]
  simp

theorem asBytes (r : Str) : ∃ b : Slice Std.U8, core.str.Str.as_bytes r = ok b ∧ b.val = Slice.val r := ⟨r,rfl,rfl⟩

theorem objc (c : CommonState (σ := σ)) (m : MachoArgs (σ := σ)) (h) :
    bald_args_parse_macho.setting.optimize (toStr "-ObjC" h) c m = ok (false,m) := by
  obtain ⟨r,e,v⟩ := cut (p := "-O") (h := small (by decide +kernel)) (text_iff.mpr (toStr_bytes "-ObjC" h)) (x := "bjC") rfl
  have l : Slice.val r = [98#u8,106#u8,67#u8] := by rw [text_iff.mp v]; decide +kernel
  unfold bald_args_parse_macho.setting.optimize
  rw [e]
  obtain ⟨b,f,g⟩ := asBytes r
  simp [f,g,core.str.Str.is_empty,l,Slice.len,UScalar.eq_equiv,LiteralText.toStr_inj]

theorem set_mode (mode : bald_args_output_mode.OutputMode) (b : Bool) :
    ∃ t, bald_args_output_mode.OutputMode.set_macho_output mode b = ok t ∧ requests t = (b,(requests mode).2.1,false) := by
  unfold bald_args_output_mode.OutputMode.set_macho_output bald_args_output_mode.OutputMode.platform
  rcases mode with g | p | r | p
  · rcases g with _ | _ | _ | _ <;>
      simp [requests,bald_args_output_mode.OutputMode.requests,bald_args_output_mode.OutputMode.saw_shared,bald_args_output_mode.OutputMode.lld,
        bald_args_output_mode.Gnu.kind,bald_args_output_mode.Gnu.was_shared,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,bald_args_elf.OutputKind.is_relocatable]
  all_goals simp [requests,bald_args_output_mode.OutputMode.requests,bald_args_output_mode.OutputMode.saw_shared,bald_args_output_mode.OutputMode.lld]

theorem not_library {a : Str} {w x q : String} (t : Text a w) (e : w = q ++ x)
    (h : ∀ p ∈ ["-weak","-needed","-reexport","-upward","-hidden"], (bytes p).isPrefixOf (bytes q) = false ∧ (bytes p).length ≤ (bytes q).length) :
    bald_args_parse_macho.library.Use.parse a = ok none := by
  have no (p : String) (m : p ∈ ["-weak","-needed","-reexport","-upward","-hidden"]) (z) :
      core.str.Str.strip_prefix core.str.pattern.PatternStr a (toStr p z) = ok none := uncut t e (h p m).1 (h p m).2
  unfold bald_args_parse_macho.library.Use.parse
  simp [no "-weak" (by simp),no "-needed" (by simp),no "-reexport" (by simp),no "-upward" (by simp),no "-hidden" (by simp),core.option.Option.map]

open Lean Parser.Tactic in
/-- An option that only changes `macho`, in `setting::take`. -/
macro "setting_to" m:term : tactic => `(tactic| (
  word_is $(mkIdent `t)
  rw [word_setting $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (by decide) (by decide) (i' := $(mkIdent `i)) (c := $(mkIdent `s).common) (m := $m)
    (by unfold bald_args_parse_macho.setting.take bald_args_macho_switches.take; walk [])] at $(mkIdent `run):ident
  rw [← given $(mkIdent `run)]))

open Lean Parser.Tactic in
macro "library_to" m:term : tactic => `(tactic| (
  word_is $(mkIdent `t)
  rw [word_library $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (by decide) (by decide) (by decide)
    (optimize_skips $(mkIdent `t) (String.append_empty).symm (by decide +kernel) (by decide +kernel) _ _) (i' := $(mkIdent `i)) (j := $(mkIdent `s).input) (m := $m)
    (by unfold bald_args_parse_macho.library.take; walk [])] at $(mkIdent `run):ident
  rw [← given $(mkIdent `run)]))

open Lean Parser.Tactic in
macro "shared_to" m:term : tactic => `(tactic| (
  word_is $(mkIdent `t)
  rw [word_shared $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (s' := { $(mkIdent `s) with common := $m }) (i' := $(mkIdent `i))
    (by unfold shared; walk [])] at $(mkIdent `run):ident
  rw [← given $(mkIdent `run)]))

end bald_args_macho_words
