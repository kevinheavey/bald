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

/-- The changes of `inspected` are those that a proof of the inputs handed on, `verdict`. -/
inductive Found (par : bald_par.Par) (context : bald_input_load.InputContext) (args : bald_args_elf.LinkArgs) :
    Option bald_fast_relink_cache.retry.ReplaceRetry → bald_fast_relink_plan.ForeignVerdict → Prop where
  /-- The input whose edit in place failed was read again (`RelinkCalls.retry_known`). -/
  | again {retry cache verdict} (opened : bald_input_load.InputContext.cache_read context = ok cache)
      (read : bald_fast_relink_cache.retry.ReplaceRetry.inspect retry par cache = ok (some verdict)) : Found par context args (some retry) verdict
  /-- All were checked (`RelinkCalls.relink_known`). -/
  | anew {retry cache verdict} (opened : bald_input_load.InputContext.cache_read context = ok cache)
      (checked : bald_fast_relink_probe.cached_replace_relink par cache args.common.inputs.deref = ok verdict) : Found par context args retry verdict

/-- The changes that a verdict stands for. Without new bytes there may still be new names. -/
inductive Stands : bald_fast_relink_plan.ForeignVerdict → ForeignChanges → Prop where
  | changed {changes} : Stands (.Changed changes) changes
  | renamed {plan update changes} (turned : bald_fast_relink_plan.NullUpdatePlan.into_update plan = ok update)
      (made : ForeignChanges.new update (.new _) = ok changes) : Stands (.Null plan) changes

theorem inspected_known {par context args retry began changes} (run : inspected par context args retry began = ok (.Ok changes)) :
    ∃ verdict, Found par context args retry verdict ∧ Stands verdict changes := by
  obtain ⟨start,budget⟩ := began
  unfold inspected at run
  peel run with o again
  peel run with verdict anew
  have found : Found par context args retry verdict := by
    cases retry with
    | none =>
      cases ParseRun.same again
      obtain ⟨⟨_,_⟩,called,same⟩ := ParseRun.bind_ok.mp anew
      cases ParseRun.same same
      obtain ⟨_,inner,same⟩ := ParseRun.bind_ok.mp called
      cases ParseRun.same same
      obtain ⟨cache,opened,checked⟩ := ParseRun.bind_ok.mp inner
      exact .anew opened checked
    | some retry =>
      obtain ⟨cache,opened,read⟩ := ParseRun.bind_ok.mp again
      cases o with
      | some v =>
        cases ParseRun.same anew
        exact .again opened read
      | none =>
        obtain ⟨⟨_,_⟩,called,same⟩ := ParseRun.bind_ok.mp anew
        cases ParseRun.same same
        obtain ⟨_,inner,same⟩ := ParseRun.bind_ok.mp called
        cases ParseRun.same same
        obtain ⟨cache,opened,checked⟩ := ParseRun.bind_ok.mp inner
        exact .anew opened checked
  refine ⟨verdict,found,?_⟩
  cases verdict with
  | Changed changes1 =>
    cases ParseRun.same run
    exact .changed
  | Null plan =>
    dsimp only at run
    peel run with cache opened
    peel run with b laid
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    peel run with update seen
    peel run with o1 borrowed
    peel run with r renames
    peel run with b1 empty
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · simp at run
    peel run with update1 turned
    peel run with changes1 made
    cases ParseRun.same run
    exact .renamed turned made
  | Full miss =>
    dsimp only at run
    peel run with b quiet
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with r waited
      peel run with o1 told
      simp at run
    · obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run
      peel run with cache opened
      peel run with path located
      peel run with record recorded
      peel run with d elapsed
      peel run with _u noted
      peel run with a shown
      peel run with a1 shown1
      peel run with s text
      peel run with s1 text1
      simp at run

theorem churned_known {par context args previous changes} (run : churned par context args previous = ok (.Ok changes)) :
    ∃ cache, bald_input_load.InputContext.cache_read context = ok cache ∧
      bald_elf_replace_churn.churned par cache previous args.common.inputs.deref = ok (.Ok changes) := by
  unfold churned at run
  dsimp only at run
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with s text
    simp at run
  peel run with cache opened
  peel run with r asked
  refine ⟨cache,opened,?_⟩
  rw [asked]
  cases r with
  | Ok v => cases ParseRun.same run; rfl
  | Err e =>
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp run
    simp at h

/-- An attempt has passed all of these checks. `RelinkOptions` and `RelinkUnits` have what they mean. -/
structure Prepared (par : bald_par.Par) (context : bald_input_load.InputContext) (args : bald_args_elf.LinkArgs)
    (verdict : bald_fast_relink_plan.FastVerdict) (retry : Option bald_fast_relink_cache.retry.ReplaceRetry) (attempt_ : Attempt) : Prop where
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
    ((∃ previous, bald_elf_replace_churn.exchange cache = ok previous ∧
        bald_elf_replace_churn.churned par cache previous args.common.inputs.deref = ok (.Ok changes)) ∨
      ∃ verdict, Found par context args retry verdict ∧ Stands verdict changes) ∧
    bald_fast_relink_probe.changes_are_name_free changes root = ok true ∧ attempt args miss changes setup = ok attempt_

theorem prepared_known {par context args verdict retry out} (run : prepare par context args verdict retry = ok (.Ok out)) :
    Prepared par context args verdict retry out := by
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
          | exact .inr (inspected_known found1)
          | obtain ⟨cache1,opened1,found1⟩ := churned_known found1
            cases ParseRun.same (opened.symm.trans opened1)
            exact .inl ⟨previous,exchanged,found1⟩

#print axioms named_known
#print axioms inspected_known
#print axioms churned_known
#print axioms prepared_known
end bald_elf_replace_relink
