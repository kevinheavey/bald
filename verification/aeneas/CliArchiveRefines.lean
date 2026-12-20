import CliBracketRefines
import CliGroupCount

/-! Refinement of the full archive-group counter, its immediate failure
decisions and the identifiers attached to operands. On a failed call
the parser stops and observes only the returned error. -/
open Aeneas Aeneas.Std Result bald_args_state bald_args_state.bald_args_brackets
namespace CliArchive.Extracted

def grouping : Option Nat → Grouping
  | none => .Lld
  | some n => .Gnu (counter n)

def groups (s : State) : InputGroups :=
  ⟨grouping s.depth, counter s.ordinal, brackets s.scan, s.coff⟩

theorem start (lld : Bool) : InputGroups.new lld = ok (groups (initial lld)) := by
  cases lld <;> simp [InputGroups.new, scan.Ordinal.Insts.CoreDefaultDefault.default,
    LldBrackets.Insts.CoreDefaultDefault.default, Position.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default, groups,
    initial, brackets, grouping, position, show counter 0 = 0#u32 by rfl] <;> rfl

theorem lazyPosition (s : Scan) :
    Position.lazy (brackets s).position = ok s.region.library := by
  rcases s with ⟨⟨g, l⟩, _, _⟩
  cases g <;> cases l <;> rfl

theorem groupPosition (s : Scan) :
    Position.grouped (brackets s).position = ok s.region.grouped := by
  rcases s with ⟨⟨g, l⟩, _, _⟩
  cases g <;> cases l <;> rfl

theorem override (s : State) (lazy : Bool) :
    InputGroups.set_coff_lazy lazy (groups s) = ok (groups { s with coff := some lazy }) := by
  rfl

private theorem unwrap (c : Option Bool) (l : Bool) : core.option.Option.unwrap_or c l = c.getD l := by
  cases c <;> rfl

theorem lazyOperand (s : State) :
    InputGroups.lazy (groups s) = ok s.lazyInput := by
  unfold InputGroups.lazy groups
  simp [lazyPosition, unwrap, State.lazyInput]

def Bounded (s : State) : Prop := s.ordinal ≤ limit ∧ s.depth.getD 0 ≤ limit

theorem stamp (s : State) (h : Bounded s) :
    InputGroups.operand_group (groups s) = ok (counter s.operand) ∧
    InputGroups.gnu_unclosed (groups s) = ok (counter (s.depth.getD 0)) := by
  rcases s with ⟨_ | d, n, b, c⟩
  · cases hg : b.region.grouped <;>
      simp [InputGroups.operand_group, groups, InputGroups.group, grouping, InputGroups.grouped,
        groupPosition, hg, State.operand, State.grouped, InputGroups.gnu_unclosed, scan.Ordinal.get] <;> rfl
  · have bound : d ≤ limit := h.2
    have z : counter 0 = 0#u32 := rfl
    by_cases hd : d = 0 <;> cases hl : c.getD b.region.library <;>
      simp [InputGroups.operand_group, groups, InputGroups.group, grouping, InputGroups.grouped,
        InputGroups.lazy, lazyPosition, unwrap, State.lazyInput, hl, zero bound,
        State.operand, State.grouped, InputGroups.gnu_unclosed, scan.Ordinal.get, bne_iff_ne, hd, z]

def reason (f : Failure) : Str :=
  toStr f.message (by rw [Std.U32.max_eq]; cases f <;> decide +kernel)

def observe : core.result.Result Unit Str × InputGroups → Except Str InputGroups
  | (.Ok _, next) => .ok next
  | (.Err e, _) => .error e

def expected : Except Failure State → Except Str InputGroups
  | .error f => .error (reason f)
  | .ok s => .ok (groups s)

def run (s : InputGroups) (e : Edge) : Result (Except Str InputGroups) := do
  let out ← InputGroups.advance s (event e)
  ok (observe out)

set_option maxHeartbeats 2200000 in
theorem transition (s : State) (e : Edge) (h : Bounded s) :
    run (groups s) e = ok (expected (advance s e)) := by
  rcases s with ⟨depth, n, b, c⟩
  have sg := step b .startGroup
  have eg := step b .endGroup
  have sl := step b .startLib
  have el := step b .endLib
  simp only [event] at sg eg sl el
  cases depth with
  | none =>
    have hn : n ≤ limit := h.1
    cases e <;> cases hg : b.region.grouped <;> by_cases hm : n = limit <;>
      simp [run, groups, advance, State.grouped, Edge.library, Edge.opens, InputGroups.advance,
        event, grouping, scan.InputGroups.outside, InputGroups.grouped, groupPosition, hg, sg, eg, sl, el,
        allocate hn, allocate (Nat.le_refl limit), core.result.Result.Insts.CoreOpsTry.branch, hm, observe, expected,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, reason, Failure.message]
  | some d =>
    have hn : n ≤ limit := h.1
    have hd : d ≤ limit := h.2
    cases e <;> cases d <;>
      simp [run, groups, advance, State.grouped, Edge.library, Edge.opens, InputGroups.advance,
        event, grouping, scan.InputGroups.outside, InputGroups.grouped, sg, eg, sl, el,
        allocate hn, core.result.Result.Insts.CoreOpsTry.branch, observe, expected, zero hd,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, reason, Failure.message,
        increment hd, lift, core.option.Option.ok_or, bne_iff_ne]
    all_goals try rw [decrement hd, bind_ok]
    all_goals split_ifs <;> simp_all

theorem bounded (s t : State) (e : Edge) (hs : Bounded s) (h : advance s e = .ok t) : Bounded t := by
  unfold Bounded at *
  unfold advance at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try split at h
  all_goals cases h
  all_goals simp_all
  all_goals try omega
  split
  · simp_all; omega
  · omega

def decisions (s : State) : List Edge → Except Failure State
  | [] => .ok s
  | e :: es => (advance s e).bind fun t => decisions t es

def execute (s : InputGroups) : List Edge → Result (Except Str InputGroups)
  | [] => ok (.ok s)
  | e :: es => do
    let result ← run s e
    match result with
    | .error f => ok (.error f)
    | .ok t => execute t es

theorem sequence (s : State) (es : List Edge) (h : Bounded s) :
    execute (groups s) es = ok (expected (decisions s es)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [execute, transition s e h, bind_ok, decisions]
    cases he : advance s e with
    | error => rfl
    | ok t => exact ih t (bounded s t e h he)

theorem fromStart (lld : Bool) (es : List Edge) :
    (do let s ← InputGroups.new lld
        execute s es) = ok (expected (decisions (initial lld) es)) := by
  rw [start, bind_ok]
  exact sequence _ _ (by cases lld <;> simp [Bounded, initial])

theorem report (s : State) (lld : Bool) :
    (if lld then InputGroups.lld_error (groups s) else InputGroups.lib_error (groups s)) =
      ok ((s.scan.problem lld).map message) := by
  cases lld <;> exact read _ _

end CliArchive.Extracted
