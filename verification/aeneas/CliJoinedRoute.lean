import CliPrepare
import CliCanonical
import CliRouteRefines

/-! Connect raw joined values to the ELF handler. The three long
spellings below reach an operand arm without allocating a new name.
Even an empty value or a suffix that includes '=' is consumed in place. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_spelling bald_args_parse_a.link_mode
open CliText CliSpelling CliWords.Extracted CliMode CliMode.Extracted CliOperand

namespace CliRoute

attribute [local implicit_reducible] Str

theorem partitioned (arg key value : Str)
    (head : 61#u8 ∉ bytes key)
    (input : bytes arg = bytes key ++ 61#u8 :: bytes value) :
    parts arg = some (key, value) := by
  have plain : ∀ a ∈ bytes key, (a != 61#u8) = true := by
    intro a mem
    exact bne_iff_ne.mpr (fun eq => head (eq ▸ mem))
  simp only [parts, input, List.takeWhile_append_of_pos plain]
  simp [bytes, Str.takeBytes, Str.dropBytes, show Slice.val arg = _ from input]

inductive JoinedField
  | out | dir | lib

def JoinedField.key : JoinedField → Str
  | .out => toStr "--output"
  | .dir => toStr "--library-path"
  | .lib => toStr "--library"

def JoinedField.slot : JoinedField → Slot
  | .out => .out
  | .dir => .dir
  | .lib => .lib

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

private theorem properties (f : JoinedField) (syntaxLld llvm : Bool) :
    61#u8 ∉ bytes f.key ∧ accepts f.key syntaxLld = true ∧
      CliCanonical.plan f.key syntaxLld = none ∧ spelling f.key = none ∧
      need f.key llvm false = .value f.slot := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases f <;> decide +kernel
  · cases f <;> cases syntaxLld <;> decide +kernel
  · cases f <;> cases syntaxLld <;> decide +kernel
  · rw [← Option.isNone_iff_eq_none]
    cases f <;> decide +kernel
  · cases f <;> simp (disch := decide +kernel) [need, JoinedField.key, JoinedField.slot, ite_eq_right]

theorem attached {I : Type} (it : Iterator I Str) (i : I) (lld llvm syntaxLld : Bool)
    (h : List Kind) (f : JoinedField) (arg value : Str)
    (input : bytes arg = bytes f.key ++ 61#u8 :: bytes value) :
    (do
      let (w, c) ← ArgumentCursor.split it ⟨i, none, syntaxLld⟩ arg
      let replacement ← canonical_parts w syntaxLld
      let routed ← route (cursor it) (encode (describe lld h)) w c llvm false false
      ok (replacement, routed)) =
      ok (none, some (.Value (supply lld f.slot value)),
        encode (describe lld h), (⟨i, none, syntaxLld⟩ : ArgumentCursor I)) := by
  obtain ⟨plain, yes, keep, other, owns⟩ := properties f syntaxLld llvm
  have regular : arg ≠ toStr "-undefined" := by
    intro eq
    have has : 61#u8 ∈ bytes arg := by simp [input]
    rw [eq] at has
    exact (show 61#u8 ∉ bytes (toStr "-undefined") by decide +kernel) has
  rw [normal it _ _ (.inl regular)]
  simp only [joined, partitioned _ _ _ plain input, yes, ↓reduceIte, bind_ok]
  simp [CliCanonical.classify, keep, fallback _ _ _ _ _ _ other, owns, CliOperand.consume, cursor, buffered]

/-- Start before the parser's split and rewrite decisions. After validation
these ELF options, including empty values, reach the handler and leave the
remaining raw words untouched under either semantic personality. -/
theorem parserAttached {σ : Type} [CliWidths.Tables σ] {I : Type} (it : Iterator I Str)
    (i : I) (bfd : Bool) (h : List Kind) (f : JoinedField) (arg value : Str)
    (input : bytes arg = bytes f.key ++ 61#u8 :: bytes value) :
    (do
      let ((w, replacement), c) ← bald_args_pe_gnu.ParserDriver.prepare_argument it (.Elf bfd) ⟨i, none, true⟩ arg arg false false
      let routed ← route (cursor it) (encode (describe (!bfd) h)) w c true false false
      ok (replacement, routed)) =
      ok (none, some (.Value (supply (!bfd) f.slot value)),
        encode (describe (!bfd) h), (⟨i, none, true⟩ : ArgumentCursor I)) := by
  obtain ⟨plain, yes, keep, other, owns⟩ := properties f true true
  have regular : arg ≠ toStr "-undefined" := by
    intro eq
    have has : 61#u8 ∈ bytes arg := by simp [input]
    rw [eq] at has
    exact (show 61#u8 ∉ bytes (toStr "-undefined") by decide +kernel) has
  have dash : [45#u8].isPrefixOf (bytes arg) = true := by
    rw [input]
    have h : [45#u8].isPrefixOf (bytes f.key) = true := by cases f <;> decide +kernel
    simp only [List.isPrefixOf_iff_prefix] at h ⊢
    exact h.trans (List.prefix_append _ _)
  have split := CliNormalize.choose it (.Elf bfd) ⟨i,none,true⟩ arg arg false false
  simp [CliNormalize.strategy, regular, dash] at split
  unfold bald_args_pe_gnu.ParserDriver.prepare_argument
  rw [split, normal it _ _ (.inr rfl)]
  simp only [joined, partitioned _ _ _ plain input, yes, ↓reduceIte, bind_ok]
  simp [CliNormalize.canonical, CliNormalize.replacement, CliDriver.Parser.model, keep,
    fallback _ _ _ _ _ _ other, owns, CliOperand.consume, cursor, buffered]

end CliRoute
