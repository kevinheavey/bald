import CliRouteRefines

/-! Sequential composition on normalized ELF words. The cursor and dispatch
are extracted. A value is an instruction for the driver to execute and a
nonmember is an explicit handoff, never silently skipped. Iteration models
the path where preceding value instructions succeed. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator IteratorStream
open bald_args_parse_a.link_mode bald_args_parse_a.bald_args_output_mode
open bald_args_parse_a.bald_args_state.operand bald_args_spelling
open CliMode CliMode.Extracted CliOperand CliWords.Extracted CliVisibleModes
open CliHead.Extracted

namespace CliRoute

inductive Trace
  | done (result : Answer)
  | conflict (reason : Str)
  | missing (flag : Str)
  | pass (head : Str) (output : OutputMode)
  | value (operand : Operand) (rest : Trace)
  | timeout

/-- Account for each word exactly once, following the request history
newest first. The head alone determines ownership, regardless of what
the owned word looks like. -/
def expect (llvm lld : Bool) (h : List Kind) : List Str → Trace
  | [] => .done (resolved (finish (describe lld h)))
  | w :: ws =>
    match spelling w with
    | some tag =>
      match request tag with
      | none => expect llvm lld h ws
      | some k =>
        match check lld h k with
        | some e => .conflict (message e)
        | none => expect llvm lld (k :: h) ws
    | none =>
      match need w llvm false with
      | .pass => .pass w (encode (describe lld h))
      | .bare => .value (.Library (toStr "")) (expect llvm lld h ws)
      | .value slot =>
        match ws with
        | [] => .missing (flag slot)
        | v :: rest => .value (supply lld slot v) (expect llvm lld h rest)

private def empty : alloc.vec.Vec (Head Unit) := .from [] (by simp)

private theorem empty_val : empty.val = [] := by simp [empty]

variable {I : Type} (it : Iterator I Str)

def walk (llvm : Bool) : Nat → OutputMode → ArgumentCursor I → Result Trace
  | 0, _, _ => ok .timeout
  | n+1, s, c => do
    let (head, _, _, i) ← bald_args_parser.next_option (cursor it) none empty c
    match head with
    | none =>
      let answer ← s.resolve false
      ok (.done answer)
    | some (_, w) =>
      let (action, t, j) ← route (cursor it) s w i llvm false false
      match action with
      | none => ok (.pass w t)
      | some (.Switch _ (.Err e)) => ok (.conflict e)
      | some (.Switch _ (.Ok ())) => walk llvm n t j
      | some (.Value (.Missing flag)) => ok (.missing flag)
      | some (.Value value) =>
        let rest ← walk llvm n t j
        ok (.value value rest)

theorem stream (llvm lld : Bool) (h : List Kind) (n : Nat)
    (c : ArgumentCursor I) (ws : List Str) (input : Reads (cursor it).next c ws)
    (room : ws.length < n) :
    walk it llvm n (encode (describe lld h)) c = ok (expect llvm lld h ws) := by
  induction n generalizing h ws c with
  | zero => omega
  | succ n ih =>
    cases input with
    | nil stop =>
      simp [walk, fresh _ _ _ _ _ empty_val stop, CliMode.Extracted.resolve, expect]
    | @cons _ i w ws step rest =>
      have shorter : ws.length < n := by simpa using room
      simp [walk, fresh _ _ _ _ _ empty_val step, expect]
      cases tag : spelling w with
      | some mode =>
        simp [switch _ _ _ _ _ _ _ tag, selection]
        cases req : request mode with
        | none => exact ih h i ws rest shorter
        | some k =>
          cases test : check lld h k with
          | some e => simp [test, selected]
          | none => simp [test, selected, ih (k :: h) i ws rest shorter]
      | none =>
        rw [fallback _ _ _ _ _ _ tag]
        cases arity : need w llvm false with
        | pass => simp [CliOperand.consume]
        | bare => simp [CliOperand.consume, ih h i ws rest shorter]
        | value slot =>
          cases rest with
          | nil stop => simp [CliOperand.consume, stop]
          | @cons _ j v vs value tail =>
            have enough : vs.length < n := by simp at shorter; omega
            cases slot <;> simp [CliOperand.consume, value, supply, ih h j vs tail enough]
            split_ifs <;> simp

/-- Start from the actual argument slice, with no retries or expanded
short switches. No arity table or ownership assumption is supplied. -/
theorem arguments (llvm lld : Bool) (args : Slice Str) :
    (do
      let s ← OutputMode.new lld
      let c ← ArgumentCursor.new (IteratorSliceIter Str) ⟨args, 0⟩ llvm
      walk (IteratorSliceIter Str) llvm (args.val.length + 1) s c) =
    ok (expect llvm lld [] args.val) := by
  have start : initial lld = describe lld [] := by cases lld <;> rfl
  rw [CliMode.Extracted.new, start, bind_ok, CliWords.Extracted.new, bind_ok]
  exact stream _ _ _ _ _ _ _ (contents _ _ _ (IteratorStream.slice args)) (by omega)

def Trace.terminal : Trace → Trace
  | .value _ rest => rest.terminal
  | t => t

/-- Keep switches fixed and vary only actual values. The unchanged
suffix can contain anything, including a missing operand or a handoff. -/
inductive SameHeads (llvm : Bool) : List Str → List Str → Prop
  | suffix (ws) : SameHeads llvm ws ws
  | switch {w tag ws vs} (known : spelling w = some tag) (tail : SameHeads llvm ws vs) :
      SameHeads llvm (w :: ws) (w :: vs)
  | operand {w slot ws vs} (a b : Str) (other : spelling w = none)
      (owned : need w llvm false = .value slot) (tail : SameHeads llvm ws vs) :
      SameHeads llvm (w :: a :: ws) (w :: b :: vs)

theorem output (llvm : Bool) (a b : Str) (ws : List Str) :
    SameHeads llvm (toStr "-o" :: a :: ws) (toStr "-o" :: b :: ws) := by
  refine .operand (slot := .out) _ _ ?_ ?_ (.suffix ws)
  · simp [spelling, CliSwitch.Extracted.catalogue, CliSwitch.Extracted.lookup, CliNumeric.identical]
  · simp [need]

theorem preserve {llvm : Bool} (lld : Bool) {ws vs : List Str} (h : List Kind)
    (edits : SameHeads llvm ws vs) :
    (expect llvm lld h ws).terminal = (expect llvm lld h vs).terminal := by
  induction edits generalizing h with
  | suffix => rfl
  | @switch w tag ws vs known _ ih =>
    simp only [expect, known]
    cases request tag with
    | none => exact ih h
    | some k =>
      simp only
      cases check lld h k with
      | some e => rfl
      | none => exact ih (k :: h)
  | operand a b other owned _ ih =>
    simp [expect, other, owned, Trace.terminal, ih]

def outcome (llvm lld : Bool) (args : Slice Str) : Result Trace := do
  let s ← OutputMode.new lld
  let c ← ArgumentCursor.new (IteratorSliceIter Str) ⟨args, 0⟩ llvm
  let t ← walk (IteratorSliceIter Str) llvm (args.val.length + 1) s c
  ok t.terminal

private theorem terminal (llvm lld : Bool) (args : Slice Str) :
    outcome llvm lld args = ok (expect llvm lld [] args.val).terminal := by
  have finish := congrArg (fun m => m >>= fun t => ok (Trace.terminal t)) (arguments llvm lld args)
  simpa only [outcome, Bind.bind, Aeneas.Std.bind_assoc, bind_ok] using finish

theorem independent (llvm lld : Bool) (a b : Slice Str) (same : SameHeads llvm a.val b.val) :
    outcome llvm lld a = outcome llvm lld b := by
  rw [terminal, terminal, preserve lld [] same]

end CliRoute
