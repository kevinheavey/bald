import UndefinedDiagnose

/-! When Bald refuses a link because nothing defines a n. `UndefinedCandidates` finds the names, and
`FoundReferences` their live uses. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_undefined_diagnose bald_undefined_diagnose.verdict
open bald_args_elf (UndefAction Unresolved)
namespace UndefinedVerdict
variable {policy : Policy} {n : Name} {uses : Uses} {r : bald_resolve_types.StrongReference}

/-- No option waives undefined names. -/
structure Strict (policy : Policy) (n : Name) : Prop where
  action : policy.action = .Fail
  unresolved : policy.unresolved ≠ .IgnoreAll ∧ policy.unresolved ≠ .IgnoreInObjectFiles
  ignored : n.ignored = false

/-- A live use gives every strong reference a place to report. -/
theorem located {file : Std.Usize} (small : file.val < 2 ^ 32) : ∃ o, DiagnosticOrigin.from_reference r (some file) = ok (some o) := by
  have top : file.val ≤ U32.rMax := by simp [U32.rMax]; omega
  cases r with
  | Forced =>
    refine ⟨.File (UScalar.cast .U32 file), ?_⟩
    simp [DiagnosticOrigin.from_reference, core.option.Option.map, bald_input_types.FileId.from_usize_unchecked, lift, top,
      DiagnosticOrigin.from_reference.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDiagnosticOrigin.call_once]
  | File f => exact ⟨.File f, rfl⟩
  | Expression => exact ⟨.Expression, rfl⟩

/-- A strong reference to such a name is an error if a live relocation uses the name. -/
theorem live_refused (strict : Strict policy n) {file : Std.Usize} (small : file.val < 2 ^ 32) (live : uses.live = some file) :
    ∃ o, judge policy n uses (some r) = ok (.Undefined o .Fail) := by
  obtain ⟨act, ⟨a, b⟩, ign⟩ := strict
  obtain ⟨o, place⟩ := located (r := r) small
  refine ⟨o, ?_⟩
  have other : UndefAction.Insts.CoreCmpPartialEqUndefAction.eq .Fail .ReportOnly = ok false := by
    simp [UndefAction.Insts.CoreCmpPartialEqUndefAction.eq, Discriminant.read_discriminant, UndefAction.read_discriminant]
  have same : UndefAction.diagnostic .Fail policy.ld_lld = ok .Fail := by cases policy.ld_lld <;> simp [UndefAction.diagnostic, other]
  unfold judge
  simp only [live, place, act, same, other, ign, core.option.Option.is_none, Option.isNone_some, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]
  generalize policy.unresolved = un at a b ⊢
  by_cases v : n.visibility = 0#u8 <;> cases policy.shared <;> cases n.versioned <;> cases policy.ld_lld <;> cases o <;> cases un <;>
    first | exact absurd rfl a | exact absurd rfl b | simp [v]

/-- In GNU ld's mode no option waives a hidden name that a live relocation uses. -/
theorem hidden_refused (gnu : policy.ld_lld = false) (hidden : n.visibility ≠ 0#u8) {file : Std.Usize} (small : file.val < 2 ^ 32)
    (live : uses.live = some file) : ∃ o, judge policy n uses (some r) = ok (.Undefined o .Fail) := by
  obtain ⟨o, place⟩ := located (r := r) small
  refine ⟨o, ?_⟩
  have same : ∃ a, UndefAction.diagnostic policy.action false = ok a := ⟨_, rfl⟩
  obtain ⟨a, same⟩ := same
  unfold judge
  simp only [live, place, gnu, same, hidden, core.option.Option.is_none, Option.isNone_some, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]
  cases o <;> simp

/-- A name with default visibility that only objects refer to passes if no live relocation uses it. -/
theorem unused_passes (shown : n.visibility = 0#u8) (object : r ≠ .Expression) (dead : uses.live = none) :
    judge policy n uses (some r) = ok .Accepted ∨ judge policy n uses (some r) = ok .Dropped := by
  obtain ⟨vis, ver, ig⟩ := n
  obtain ⟨lv, dis⟩ := uses
  simp only at shown dead
  subst shown dead
  cases r <;> simp_all [judge, DiagnosticOrigin.from_reference, core.option.Option.map, core.option.Option.is_none]

#print axioms live_refused
#print axioms hidden_refused
#print axioms unused_passes
end UndefinedVerdict
