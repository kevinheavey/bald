import ElfReplaceRelink
import ParseRun

/-! What Bald has checked when it lays an object out again. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_elf_replace_relink
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_fast_relink_plan (ForeignChanges)

theorem named_known {changes root out} (run : named changes root = ok (.Ok out)) :
    out = changes ∧ bald_fast_relink_probe.changes_are_name_free changes root = ok true := by
  unfold named at run
  peel run with free asked
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · cases ParseRun.same run
    subst yes
    exact ⟨rfl,asked⟩
  · peel run with s text
    simp at run

/-- An attempt has passed all of these checks. `RelinkOptions` and `RelinkUnits` have what they mean. -/
structure Prepared (par : bald_par.Par) (context : bald_input_load.InputContext) (args : bald_args_elf.LinkArgs)
    (verdict : bald_fast_relink_plan.FastVerdict) (attempt_ : Attempt) : Prop where
  incremental : args.elf.linking.incremental = true
  /-- An edit in place was refused for a reason that this patch can handle. -/
  miss : ∃ miss kind, verdict = .Full miss ∧ bald_elf_replace_admit.Inspection.for_miss miss = ok (some kind)
  /-- It can follow the options. -/
  options : bald_elf_replace_admit.refusal args = ok none
  script : ∃ cache path, bald_input_load.InputContext.cache_read context = ok cache ∧
    bald_input_cache_state.CacheRead.cache_path cache = ok path ∧ bald_fast_relink_probe.scripted path = ok false
  /-- The changes of the attempt come from a proof of the inputs, and names of inputs do not reach the output. -/
  changes : ∃ cache root changes miss setup, bald_input_load.InputContext.cache_read context = ok cache ∧
    bald_input_cache_state.CacheRead.chroot cache = ok root ∧
    ((∃ previous, bald_elf_replace_churn.exchange cache = ok previous ∧ churned par context args previous = ok (.Ok changes)) ∨
      ∃ retry began, inspected par context args retry began = ok (.Ok changes)) ∧
    bald_fast_relink_probe.changes_are_name_free changes root = ok true ∧ attempt args miss changes setup = ok attempt_

theorem prepared_known {par context args verdict retry out} (run : prepare par context args verdict retry = ok (.Ok out)) :
    Prepared par context args verdict out := by
  unfold prepare at run
  obtain ⟨on,run⟩ | ⟨_,run⟩ := tested run
  case' inr =>
    peel run with full asked
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with cache opened
      peel run with path located
      peel run with _u rested
      simp at run
    · simp at run
  peel run with cache opened
  peel run with previous exchanged
  cases verdict with
  | Null _ => simp at run
  | Patch _ =>
    dsimp only at run
    peel run with o asked
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with r recorded
      peel run with _u served
      simp at run
    · simp at run
  | Full miss =>
    dsimp only at run
    peel run with began started
    peel run with o found_
    peel run with r supplied
    pass run with kind is
    subst is
    have found : o = some kind := by
      cases o with
      | some x => simpa [core.option.Option.ok_or_else] using supplied
      | none =>
        obtain ⟨_,_,supplied⟩ := ParseRun.bind_ok.mp supplied
        simp at supplied
    subst found
    peel run with why asked
    cases why with
    | some why =>
      dsimp only at run
      peel run with r1 recorded
      peel run with _u unserved
      peel run with s text
      simp at run
    | none =>
    dsimp only at run
    peel run with path located
    peel run with script scripting
    obtain ⟨_,run⟩ | ⟨plain,run⟩ := tested run
    · peel run with r1 recorded
      peel run with _u unserved
      peel run with s text
      simp at run
    have plain : script = false := by simpa using plain
    subst plain
    peel run with r1 recorded
    obtain ⟨⟨r2,_⟩,pausing,run⟩ := ParseRun.bind_ok.mp run
    pass run with retried is
    subst is
    peel run with output kinds
    peel run with o3 copied
    peel run with version shared
    peel run with o4 copied1
    peel run with o5 policy
    peel run with exports shared1
    peel run with required needed
    peel run with broad compared
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    case' inl =>
      peel run with calls called
      peel run with r3 supported
      peel run with r4 mapped
      pass run with _v is
    all_goals
      peel run with parallel counted
      peel run with state fetching
      peel run with units compared
      obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
      all_goals
        peel run with r found1
        pass run with changes is
        subst is
        peel run with root rooted
        peel run with r free
        pass run with changes1 is
        subst is
        peel run with a tried
        cases ParseRun.same run
        obtain ⟨rfl,free⟩ := named_known free
        refine ⟨on,⟨miss,kind,rfl,found_⟩,asked,⟨cache,path,opened,located,scripting⟩,
          ⟨cache,root,changes1,miss,_,opened,rooted,?_,free,tried⟩⟩
        first
          | exact .inl ⟨previous,exchanged,found1⟩
          | exact .inr ⟨retry,_,found1⟩

#print axioms named_known
#print axioms prepared_known
end bald_elf_replace_relink
