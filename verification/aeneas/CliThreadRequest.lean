import CliWordsRefines
import CliThreadState

/-! Dispatch after the required separate operand cases. A non-numeric
GNU lookahead is returned intact to the caller, even when buffered. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_threads bald_args_spelling CliWords.Extracted CliText
open CliDriver (numericBytes)
open IteratorStream
namespace CliThreads

variable {I : Type} (it : Iterator I Str)

private abbrev test := P.Insts.CoreOpsFunctionFnOnceTupleShared0StrOptionShared0Str

theorem single (c : ArgumentCursor I) :
    Request.remaining it (toStr "--no-threads") c = ok (some .Single, c) := by
  simp [Request.remaining, core.str.traits.PartialEqStr.eq]

private theorem optional (c d : ArgumentCursor I) (v : Option Str)
    (look : ArgumentCursor.next_if_map it test c scan.thread_count_operand = ok (v, d)) :
    Request.remaining it (toStr "--threads") c =
      ok (some (match v with | none => .Automatic | some w => .Count w), d) := by
  have distinct : toStr "--threads" ≠ toStr "--no-threads" := by decide +kernel
  cases v <;> simp [Request.remaining, core.str.traits.PartialEqStr.eq, distinct, look]

theorem bare (c d : ArgumentCursor I) (stop : advance it c = ok (none, d)) :
    Request.remaining it (toStr "--threads") c = ok (some .Automatic, d) :=
  optional it c d none (exhausted it test _ c d stop)

theorem peek (c : ArgumentCursor I) (w : Str) (ws : List Str)
    (input : Reads (cursor it).next c (w :: ws)) (edges : CliNumeric.AsciiEdges w) :
    let take := numericBytes (CliCount.code w)
    ∃ d, Request.remaining it (toStr "--threads") c =
        ok (some (if take then .Count w else .Automatic), d) ∧
      Reads (cursor it).next d (if take then ws else w :: ws) := by
  have call : test.call_once scan.thread_count_operand w =
      ok (if numericBytes (CliCount.code w) then some w else none) := CliNumeric.threads w edges
  dsimp only
  split <;> rename_i h
  · rw [ite_eq_left h] at call
    cases input with
    | @cons _ d _ _ step rest =>
      exact ⟨d, optional it c d (some w) (claimed it test _ _ _ _ _ step call), rest⟩
  · rw [ite_eq_right h] at call
    obtain ⟨d, read, rest⟩ := restore it test _ c w ws input call
    exact ⟨d, optional it c d none read, rest⟩

def joined (s : Str) : Option Request :=
  let p := bytes (toStr "--threads=")
  if p.isPrefixOf (bytes s) then some (.Count (Str.dropBytes s p.length)) else none

theorem other (c : ArgumentCursor I) (s : Str) (on : s ≠ toStr "--threads")
    (off : s ≠ toStr "--no-threads") :
    Request.remaining it s c = ok (joined s, c) := by
  simp [Request.remaining, core.str.traits.PartialEqStr.eq, on, off,
    core.str.Str.strip_prefix, core.str.pattern.width, joined, bytes]
  split <;> simp_all

end CliThreads
