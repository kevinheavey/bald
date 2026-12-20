import CliInputs
import CliBracketState

/-! The Rust scanner uses four positions and a separate open-library bit.
In every reachable position the latter agrees with the lazy bit. -/
open Aeneas Aeneas.Std Result bald_args_state bald_args_state.bald_args_brackets
namespace CliArchive.Extracted

def event : Edge → Bracket
  | .startGroup => .StartGroup
  | .endGroup => .EndGroup
  | .startLib => .StartLib
  | .endLib => .EndLib

def position (r : Region) : Position :=
  match r.grouped, r.library with
  | false, false => .Outside
  | true, false => .Group
  | true, true => .LibraryGroup
  | false, true => .UngroupedLibrary

def diagnostic : Problem → bald_args_brackets.Error
  | .nestedGroup => .NestedGroup
  | .strayGroup => .StrayEndGroup
  | .nestedLib => .NestedLib
  | .libInGroup => .LibInGroup
  | .strayLib => .StrayEndLib

def message (p : Problem) : Str := toStr p.message (by rw [Std.U32.max_eq]; cases p <;> decide +kernel)

def brackets (s : Scan) : LldBrackets :=
  ⟨position s.region, s.both.map diagnostic, s.region.library, s.libraries.map diagnostic⟩

set_option maxHeartbeats 1000000 in
theorem step (s : Scan) (e : Edge) :
    (brackets s).advance (event e) = ok (brackets (s.step e)) := by
  rcases s with ⟨⟨g, l⟩, a, b⟩
  cases e <;> cases g <;> cases l <;> cases a <;> cases b <;>
    simp [brackets, LldBrackets.advance, position, event, core.option.Option.is_none, Scan.step,
      violation, move, Edge.library, Edge.opens, Position.grouped, Position.lazy,
      bald_args_state.core.option.Option.or, uncurry, diagnostic]

theorem history (s : Scan) (es : List Edge) :
    es.foldlM (fun r e => LldBrackets.advance r (event e)) (brackets s) =
      ok (brackets (es.foldl Scan.step s)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [List.foldlM, step, ih]

def readError (lld : Bool) (b : LldBrackets) : Result (Option Str) :=
  if lld then b.error else LldBrackets.impl.lib_error b

theorem read (lld : Bool) (s : Scan) :
    readError lld (brackets s) = ok ((s.problem lld).map message) := by
  rcases s with ⟨r, a, b⟩
  cases lld
  · cases b with
    | none => rfl
    | some p => cases p <;>
      simp [readError, brackets, Scan.problem, diagnostic, LldBrackets.impl.lib_error,
        core.option.Option.map, P.Insts.CoreOpsFunctionFnOnceTupleErrorSharedStaticStr.call_once,
        bald_args_brackets.Error.message, message, Problem.message]
  · cases a with
    | none => rfl
    | some p => cases p <;>
      simp [readError, brackets, Scan.problem, diagnostic, LldBrackets.error,
        core.option.Option.map, P.Insts.CoreOpsFunctionFnOnceTupleErrorSharedStaticStr.call_once,
        bald_args_brackets.Error.message, message, Problem.message]

theorem earliest (lld : Bool) (es : List Edge) :
    (do let b ← es.foldlM (fun r e => LldBrackets.advance r (event e)) (brackets {})
        readError lld b) = ok ((problems lld {} es).head?.map message) := by
  rw [history, bind_ok, read, first]
  cases lld <;> rfl

end CliArchive.Extracted
