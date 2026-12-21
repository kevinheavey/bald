import CliJoined
import CliLongRefines

/-! Canonical dash count, after optional splitting. Compare names up to
the first '=' but pass the entire body to the renderer. Returning none
keeps the spelling supplied by the caller. -/
open Aeneas Aeneas.Std Result bald_args_spelling
open CliChoice.Extracted CliText CliSpelling

namespace CliCanonical

attribute [local implicit_reducible] Str
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

def attached : List Str :=
  [toStr "Ttext", toStr "Tdata", toStr "Tbss", toStr "Ttext-segment", toStr "Trodata-segment",
   toStr "Tldata-segment", toStr "hash-style", toStr "plugin-opt", toStr "flto",
   toStr "flto-partition", toStr "fuse-ld"]

theorem attached_single (s : Str) :
    canonical_parts.attached_single s = ok (decide (s ∈ attached)) := by
  rw [← lookup]
  simp only [canonical_parts.attached_single, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, attached, listed, distribute]

def forced : List Str :=
  [toStr "base_file", toStr "compat-implib", toStr "disable-auto-image-base",
   toStr "disable-auto-import", toStr "disable-long-section-names", toStr "disable-reloc-section",
   toStr "disable-runtime-pseudo-reloc", toStr "disable-stdcall-fixup", toStr "dll-search-prefix",
   toStr "enable-auto-image-base", toStr "enable-auto-import", toStr "enable-extra-pe-debug",
   toStr "enable-extra-pep-debug", toStr "enable-long-section-names", toStr "enable-reloc-section",
   toStr "enable-runtime-pseudo-reloc", toStr "enable-runtime-pseudo-reloc-v1",
   toStr "enable-runtime-pseudo-reloc-v2", toStr "enable-stdcall-fixup", toStr "exclude-all-symbols",
   toStr "exclude-modules-for-implib", toStr "exclude-symbols", toStr "export-all-symbols",
   toStr "file-alignment", toStr "force-exe-suffix", toStr "hash-style", toStr "heap", toStr "kill-at",
   toStr "large-address-aware", toStr "major-image-version", toStr "major-os-version",
   toStr "major-subsystem-version", toStr "minor-image-version", toStr "minor-os-version",
   toStr "minor-subsystem-version", toStr "no-demangle", toStr "out-implib", toStr "output-def",
   toStr "section-alignment", toStr "stack", toStr "support-old-code", toStr "warn-duplicate-exports"]

theorem force_double (s : Str) :
    canonical_parts.force_double s = ok (decide (s ∈ forced)) := by
  rw [← lookup]
  simp only [canonical_parts.force_double, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, forced, listed, distribute]

def folded : List Str :=
  [toStr "assert", toStr "Bstatic", toStr "Bdynamic", toStr "Bshareable", toStr "Bsymbolic",
   toStr "Bsymbolic-functions", toStr "Bno-symbolic", toStr "Bgroup", toStr "dn", toStr "dy",
   toStr "call_shared", toStr "non_shared", toStr "pie", toStr "no-pie", toStr "nostdlib",
   toStr "plugin", toStr "shared", toStr "static", toStr "soname", toStr "init", toStr "fini",
   toStr "rpath", toStr "rpath-link", toStr "export-dynamic", toStr "EL", toStr "EB", toStr "Ttext",
   toStr "Tdata", toStr "Tbss", toStr "Ttext-segment", toStr "Trodata-segment", toStr "Tldata-segment",
   toStr "dT", toStr "Qy", toStr "Ur", toStr "qmagic", toStr "flto"]

theorem to_single (s : Str) :
    canonical_parts.to_single s = ok (decide (s ∈ folded)) := by
  rw [← lookup]
  simp only [canonical_parts.to_single, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, folded, listed, distribute]

def promote (k : Str) (lld : Bool) : Bool :=
  decide (2 ≤ (bytes k).length) &&
    (decide (k ∈ forced) ||
     (decide (k ∈ CliLong.entries (bytes k).length) &&
       (lld || !short k) && decide (k ∉ folded) && decide (k ∉ attached) &&
       (lld || decide (k ≠ toStr "demangle"))))

def plan (arg : Str) (lld : Bool) : Option (Str × Str) :=
  match undash arg with
  | none => none
  | some rest =>
    match undash rest with
    | some body =>
      let fold := match parts body with
        | some (key,_) => decide (key ∈ attached)
        | none => decide (body ∈ folded)
      if fold then some (toStr "-", body) else none
    | none =>
      let key := match parts rest with
        | some (k,_) => k
        | none => rest
      if promote key lld then some (toStr "--", rest) else none

theorem classify (arg : Str) (lld : Bool) : canonical_parts arg lld = ok (plan arg lld) := by
  unfold canonical_parts plan
  rw [strip, bind_ok]
  cases undash arg with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some rest =>
    simp only [core.option.Try.branch, bind_ok, strip]
    cases undash rest with
    | some body =>
      simp only [parts_eq, bind_ok]
      cases parts body with
      | none => simp [to_single, core.bool.Bool.then_some]
      | some p => rcases p with ⟨k,v⟩; simp [attached_single, core.bool.Bool.then_some]
    | none =>
      simp only [parts_eq, bind_ok]
      cases parts rest <;> try (rename_i p; cases p)
      all_goals
        simp [Aeneas.Std.lift, core.option.Option.unwrap_or, core.str.Str.len, Slice.len, UScalar.lt_equiv,
          force_double, CliLong.classify, to_single, attached_single, single,
          core.bool.Bool.then_some, promote, bytes]
        have len (n : Nat) : 2 ≤ n ↔ ¬ n ≤ 1 := by omega
        cases lld <;> simp only [len, Bool.false_eq_true, ↓reduceIte]
        all_goals split_ifs <;> simp_all

/-- The fallback to a long name with another dash is only available
for a single dash and a parser name with no short-option conflict. -/
def aliasLong (arg : Str) : Bool :=
  match undash arg with
  | none => false
  | some key => !([45#u8].isPrefixOf (bytes key)) &&
    decide (key ∈ CliLong.entries (bytes key).length) && !short key

theorem aliasLookup (arg : Str) : bald_args_spelling.scan.parsed_long_alias arg = ok (aliasLong arg) := by
  have dash : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  simp only [bald_args_spelling.scan.parsed_long_alias, strip, bind_ok, aliasLong]
  cases undash arg with
  | none => rfl
  | some key =>
    simp only [startsChar, dash, CliLong.classify, single, bytes, bind_ok]
    cases [45#u8].isPrefixOf (Slice.val key) <;> by_cases h : key ∈ CliLong.entries (Slice.val key).length <;> simp [h]

end CliCanonical
