import CliThreadParse

/-! A rejected operand leaves the previous worker count and fallback
intact. A successful occurrence replaces both, even for a bare switch. -/
open Aeneas Aeneas.Std Result bald_args_threads CliCount
namespace CliThreads

def setting (cap : Std.Usize) (g : Grammar) : Request → Except Str Selection
  | .Automatic => .ok .Automatic
  | .Single => .ok (.Count 1#usize)
  | .Count s => match parse cap g s with
    | some w => .ok w
    | none => .error s

def valid : Request → Prop
  | .Count s => CliNumeric.AsciiEdges s
  | _ => True

def update (old : Selection) : Except Str Selection → core.result.Result Unit Str × Selection
  | .ok next => (.Ok (), next)
  | .error s => (.Err s, old)

theorem apply_eq (cap : Std.Usize) (g : Grammar) (old : Selection)
    (req : Request) (edges : valid req) :
    Threads.apply cap old req g = ok (update old (setting cap g req)) := by
  cases req with
  | Automatic | Single =>
    simp [Threads.apply, Threads.Insts.CoreDefaultDefault.default,
      Selection.Insts.CoreDefaultDefault.default, Threads.count, update, setting]
  | Count s =>
    simp only [Threads.apply, setting]
    simp only [parse_eq cap g s edges, bind_ok]
    cases parse cap g s <;> simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, update]

theorem accepted_eq (cap : Std.Usize) (g : Grammar) (old : Selection)
    (s : Str) (edges : CliNumeric.AsciiEdges s) (w : Std.Usize) :
    Threads.apply cap old (.Count s) g = ok (.Ok (), selected g s w) ↔
      count g (code s) = some w.val ∧ 1 ≤ w.val ∧ w.val ≤ cap.val := by
  rw [apply_eq cap g old (.Count s) edges, ← accepted]
  simp only [setting]
  cases parse cap g s <;> simp [update]

variable {T : Type} (test : core.ops.function.FnOnce T Unit Bool) (x : T)

/-- Only the invalid fallback case inspects the explicit jobs callback.
In particular neither a cleared nor a plain decimal setting can fail here. -/
theorem observe (state : Selection) :
    (Threads.workers state, Threads.thinlto_error test state x) =
      match state with
      | .Automatic => (ok none, ok none)
      | .Count w => (ok (some w), ok none)
      | .InvalidFallback w s =>
        (ok (some w), do
          let jobs ← test.call_once x ()
          if jobs then ok none else ok (some s)) := by
  cases state <;> rfl

def usesJobs (g : Grammar) : Bool :=
  match g with
  | .ElfLld => true
  | _ => false

theorem effective (g : Grammar) (s : Str) (w : Std.Usize) (explicit : Bool)
    (call : test.call_once x () = ok explicit) :
    Threads.workers (selected g s w) = ok (some w) ∧
    Threads.thinlto_error test (selected g s w) x =
      ok (if usesJobs g && fallback (code s) && !explicit then some s else none) := by
  cases g <;> cases explicit <;> cases h : fallback (code s) <;>
    simp [selected, usesJobs, h, Threads.workers, Threads.thinlto_error, call]

end CliThreads
