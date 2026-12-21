import CliThreadPrepare
import CliPrefixRefines

/-! Compose the production entry points used in the driver handler.
The mandatory LLVM count is taken first, before the optional GNU claim. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator IteratorStream
open bald_args_threads bald_args_spelling bald_args_parse_a.link_mode
open bald_args_parse_a.bald_args_output_mode
open CliText CliRoute CliOperand CliWords.Extracted CliMode CliMode.Extracted
namespace CliThreads

inductive Action
  | request (r : Request)
  | routed (action : Route)
  | pass

variable {I : Type} (it : Iterator I Str)

def dispatch (m : OutputMode) (llvm : Bool) (arg : Str) (c : ArgumentCursor I) :
    Result (Action × OutputMode × ArgumentCursor I) := do
  let (answer, after, d) ← route (cursor it) m arg c llvm false false
  match answer with
  | some (.Value (.Threads s)) => ok (.request (.Count s), after, d)
  | some a => ok (.routed a, after, d)
  | none =>
    let (req, e) ← Request.remaining it arg d
    match req with
    | none => ok (.pass, after, e)
    | some r => ok (.request r, after, e)

abbrev mode (lld : Bool) (h : List Kind) := encode (describe lld h)

theorem afterRoute (h : List Kind) (lld llvm : Bool) (c d : ArgumentCursor I) (arg : Str)
    (req : Request) (other : spelling arg = none) (free : need arg llvm false = .pass)
    (read : Request.remaining it arg c = ok (some req, d)) :
    dispatch it (mode lld h) llvm arg c = ok (.request req, mode lld h, d) := by
  simp [dispatch, mode, CliRoute.fallback _ _ _ _ _ _ other, free, consume, read]

private theorem notSwitch : spelling (toStr "--threads") = none := by
  rw [← Option.isNone_iff_eq_none]; decide +kernel

private theorem optional : need (toStr "--threads") false false = .pass := by
  simp (disch := decide +kernel) [need, ite_eq_right]

private theorem required : need (toStr "--threads") true false = .value .threads := by
  simp (disch := decide +kernel) [need, ite_eq_right]

theorem llvm (h : List Kind) (lld : Bool) (c d : ArgumentCursor I) (v : Option Str)
    (step : advance it c = ok (v, d)) :
    dispatch it (mode lld h) true (toStr "--threads") c = ok
      ((match v with
        | some s => .request (.Count s)
        | none => .routed (.Value (.Missing (toStr "--threads")))), mode lld h, d) := by
  cases v <;> simp [dispatch, mode, CliRoute.fallback _ _ _ _ _ _ notSwitch, required, consume,
    cursor, step, flag, supply]

theorem gnu (h : List Kind) (lld : Bool) (c : ArgumentCursor I) (w : Str) (ws : List Str)
    (input : Reads (cursor it).next c (w :: ws)) (edges : CliNumeric.AsciiEdges w) :
    let take := CliDriver.numericBytes (CliCount.code w)
    ∃ d, dispatch it (mode lld h) false (toStr "--threads") c =
        ok (.request (if take then .Count w else .Automatic), mode lld h, d) ∧
      Reads (cursor it).next d (if take then ws else w :: ws) := by
  obtain ⟨d, read, rest⟩ := peek it c w ws input edges
  exact ⟨d, afterRoute it h lld false c d _ _ notSwitch optional read, rest⟩

theorem last (h : List Kind) (lld : Bool) (c d : ArgumentCursor I)
    (stop : advance it c = ok (none,d)) :
    dispatch it (mode lld h) false (toStr "--threads") c =
      ok (.request .Automatic, mode lld h, d) :=
  afterRoute it h lld false c d _ _ notSwitch optional (bare it c d stop)

theorem disable (h : List Kind) (lld llvm : Bool) (c : ArgumentCursor I) :
    dispatch it (mode lld h) llvm (toStr "--no-threads") c =
      ok (.request .Single, mode lld h, c) := by
  apply afterRoute it h lld llvm _ _ _ _ _ _ (single it c)
  · rw [← Option.isNone_iff_eq_none]; decide +kernel
  · have off : toStr "--no-threads" ≠ toStr "--threads" := by decide +kernel
    simp (disch := decide +kernel) [need, ite_eq_right, off]

theorem joinedRoute (h : List Kind) (lld llvm : Bool) (c : ArgumentCursor I)
    (arg v : Str) (input : attached arg v) :
    dispatch it (mode lld h) llvm arg c =
      ok (.request (.Count v), mode lld h, c) := by
  obtain ⟨miss, free, _⟩ := owned arg v input llvm
  exact afterRoute it h lld llvm _ _ _ _ miss free (attached_eq it c arg v input)

end CliThreads
