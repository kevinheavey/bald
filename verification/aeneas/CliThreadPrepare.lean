import CliThreadJoined

/-! A joined count remains attached during the preceding normalization,
even when the suffix contains another equals sign. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_spelling CliText CliRoute CliSpelling
namespace CliThreads

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem unchanged (arg v : Str) (h : attached arg v) (lld : Bool) :
    CliCanonical.plan arg lld = none := by
  have head : bytes (toStr "--threads=") = 45#u8 :: 45#u8 :: (bytes (toStr "threads") ++ [61#u8]) := by
    decide +kernel
  have body : bytes arg = 45#u8 :: 45#u8 :: (bytes (toStr "threads") ++ 61#u8 :: bytes v) := by
    rw [show bytes arg = _ from h, head]; simp
  have key : bytes (Str.dropBytes (Str.dropBytes arg 1) 1) =
      bytes (toStr "threads") ++ 61#u8 :: bytes v := by
    simp [bytes, Str.dropBytes, show Slice.val arg = _ from body]
  have parts' := partitioned _ _ _ (by decide +kernel) key
  have dash : (bytes arg).head? = some 45#u8 := by rw [body]; rfl
  have twice : (bytes (Str.dropBytes arg 1)).head? = some 45#u8 := by
    simp [bytes, Str.dropBytes, show Slice.val arg = _ from body]
  have keep : toStr "threads" ∉ CliCanonical.attached := by decide +kernel
  simp [CliCanonical.plan, undash, dash, twice, parts', keep]

theorem normalized {σ : Type} [CliWidths.Tables σ] {I : Type} (it : Iterator I Str)
    (i : I) (bfd : Bool) (arg v : Str) (h : attached arg v) :
    bald_args_pe_gnu.ParserDriver.prepare_argument it (.Elf bfd) ⟨i, none, true⟩ arg arg false false =
      ok ((arg, none), ⟨i, none, true⟩) := by
  have input : bytes arg = bytes (toStr "--threads") ++ 61#u8 :: bytes v := by
    have eq : bytes (toStr "--threads=") = bytes (toStr "--threads") ++ [61#u8] := by decide +kernel
    rw [show bytes arg = _ from h, eq]; simp
  have plain : 61#u8 ∉ bytes (toStr "--threads") := by decide +kernel
  have regular : arg ≠ toStr "-undefined" := by
    intro eq
    have has : 61#u8 ∈ bytes arg := by simp [input]
    rw [eq] at has
    exact (show 61#u8 ∉ bytes (toStr "-undefined") by decide +kernel) has
  have dash : [45#u8].isPrefixOf (bytes arg) = true := by
    rw [show bytes arg = _ from h, prefixBytes]; simp
  have keep : accepts (toStr "--threads") true = false := by decide +kernel
  have split := CliNormalize.choose it (.Elf bfd) ⟨i,none,true⟩ arg arg false false
  simp [CliNormalize.strategy, regular, dash] at split
  unfold bald_args_pe_gnu.ParserDriver.prepare_argument
  rw [split, normal it _ _ (.inr rfl)]
  simp only [CliSpelling.joined, partitioned _ _ _ plain input, keep, ↓reduceIte, Bool.false_eq_true, bind_ok]
  simp [CliNormalize.canonical, CliNormalize.replacement, CliDriver.Parser.model, unchanged _ _ h]

end CliThreads
