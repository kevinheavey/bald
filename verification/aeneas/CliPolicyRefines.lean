import CliUnresolved
import CliPolicy

/-! Project the policy switches onto the Rust setters, then check the final
preferences, including the distinction between inherited and explicit defs. -/
open Aeneas Aeneas.Std Result bald_args_unresolved bald_args_unresolved.bald_args_elf
namespace CliPolicy.Extracted

set_option maxHeartbeats 2000000

def objects : Option Bool → Bool → ObjectPolicy
  | none, false => .Inherit
  | none, true => .Defs
  | some false, _ => .Ignore
  | some true, false => .Report
  | some true, true => .ReportWithDefs

def pref : Option Bool → Preference
  | none => .Inherit
  | some false => .Ignore
  | some true => .Report

def encode (p : Policy) : UnresolvedPolicy := ⟨objects p.objects p.defs, pref p.libraries⟩

def both : Bool → Bool → Unresolved
  | false, false => .IgnoreAll
  | false, true => .IgnoreInObjectFiles
  | true, false => .IgnoreInSharedLibs
  | true, true => .ReportAll

def set (s : UnresolvedPolicy) : Flag → Result UnresolvedPolicy
  | .report a b => UnresolvedPolicy.impl.set_mode s (both a b)
  | .defs true => UnresolvedPolicy.impl.set_defs s
  | .defs false => UnresolvedPolicy.impl.set_undefs s
  | .allow b => UnresolvedPolicy.impl.set_allow_shlib_undefined s b
  | _ => ok s

theorem transition (lld : Bool) (p : Policy) (f : Flag) (h : valid p) :
    set (encode p) f = ok (encode (step lld p f)) := by
  cases f with
  | report a b =>
    rcases p with ⟨(_ | (_ | _)), l, (_ | _), w, fo, fat, q⟩ <;>
      cases a <;> cases b <;>
      simp [valid, set, encode, objects, pref, both, step, UnresolvedPolicy.impl.set_mode,
        UnresolvedPolicy.impl.defs, UnresolvedPolicy.impl.set_allow_shlib_undefined,
        Unresolved.impl.ignores_shared_libs] at h ⊢
  | defs b =>
    rcases p with ⟨(_ | (_ | _)), l, (_ | _), w, fo, fat, q⟩ <;> cases b <;> rfl
  | allow b => cases b <;> rfl
  | _ => rfl

def run (s : UnresolvedPolicy) : List Flag → Result UnresolvedPolicy
  | [] => ok s
  | f :: fs => do
    let next ← set s f
    run next fs

theorem history (lld : Bool) (p : Policy) (fs : List Flag) (h : valid p) :
    run (encode p) fs = ok (encode (fs.foldl (step lld) p)) := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    rw [run, transition lld p f h]
    simp [ih _ (invariant lld p f h)]

theorem defaults (left : Bool) (p : Policy) :
    UnresolvedPolicy.impl.resolve (encode p) left = ok (encode (resolve left p)) := by
  cases left
  · rfl
  · rcases p with ⟨(_ | (_ | _)), (_ | (_ | _)), (_ | _), w, fo, fat, q⟩ <;>
      simp [UnresolvedPolicy.impl.resolve, UnresolvedPolicy.impl.objects, UnresolvedPolicy.impl.libraries,
        Preference.Insts.CoreCmpPartialEqPreference.eq, Discriminant.read_discriminant,
        Preference.read_discriminant, encode, pref, objects, resolve]

def tag : Unresolved → String
  | .Default => "Default"
  | .ReportAll => "ReportAll"
  | .IgnoreInSharedLibs => "IgnoreInSharedLibs"
  | .IgnoreAll => "IgnoreAll"
  | .IgnoreInObjectFiles => "IgnoreInObjectFiles"

def observe (s : ResolvedPolicy) : Result (String × Bool × Preference) := do
  let m ← ResolvedPolicy.impl.mode s
  let d ← ResolvedPolicy.impl.no_undefined s
  let l ← ResolvedPolicy.impl.libraries s
  ok (tag m, d, l)

theorem output (p : Policy) (h : valid p) :
    observe (encode p) = ok (mode p, p.defs, pref p.libraries) := by
  rcases p with ⟨(_ | (_ | _)), (_ | (_ | _)), (_ | _), w, fo, fat, q⟩ <;>
    simp [valid, observe, encode, pref, objects, mode, tag, ResolvedPolicy.impl.mode,
      ResolvedPolicy.impl.no_undefined, ResolvedPolicy.impl.libraries, UnresolvedPolicy.impl.libraries,
      UnresolvedPolicy.impl.defs, Unresolved.impl.with_shlib_undefined, Preference.Insts.CoreCmpPartialEqPreference.eq,
      Discriminant.read_discriminant, Preference.read_discriminant] at h ⊢

def diag (p : Policy) : DiagnosticPolicy :=
  ⟨if p.warning then .Warning else .Error, p.forceOutput⟩

def label : UndefAction → String
  | .Fail => "Fail"
  | .Warn => "Warn"
  | .ReportOnly => "ReportOnly"

theorem diagnostics (p : Policy) (lld : Bool) :
    DiagnosticPolicy.impl.retain_output (diag p) = ok (diag (step lld p .forceOutput)) ∧
    (do let a ← DiagnosticPolicy.impl.action (diag p) lld
        ok (label a)) = ok (action lld p) := by
  rcases p with ⟨o, l, d, (_ | _), (_ | _), fat, q⟩ <;> cases lld <;>
    simp [diag, DiagnosticPolicy.impl.action, DiagnosticPolicy.impl.retain_output, label, action,
      step]

end CliPolicy.Extracted
