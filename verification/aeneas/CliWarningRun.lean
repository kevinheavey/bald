import CliWarningScan

/-! Relate the extracted warning pre-scan to the last accepted fatal
setting and the presence of any accepted suppression request. -/
open Aeneas Aeneas.Std Result CliStartup bald_driver_options
namespace CliWarnings

local instance : CliWidths.Tables CliShipped.Release := CliShipped.released
local instance : scan.Arity Unit := CliWidths.implementation
local instance : Validation Unit := validation

def history (d : Driver) (ws : List Str) : State :=
  let valid := ws.filter (accepted d)
  ((valid.filterMap (fatal d)).getLast?, valid.any (quiet d))

private theorem lastCons (x : Bool) (xs : List Bool) :
    (x :: xs).getLast? = xs.getLast?.or (some x) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [List.getLast?_cons_cons, List.getLast?_cons]
    rfl

theorem accumulated (d : Driver) (ws : List Str) (s : State) :
    ws.foldl (update d) s = ((history d ws).1.or s.1, s.2 || (history d ws).2) := by
  induction ws generalizing s with
  | nil => simp [history, Option.or]
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    cases valid : accepted d w <;> cases level : fatal d w <;>
      simp [history, update, valid, level, lastCons, Bool.or_assoc]

def enabled : Driver → Bool
  | .Elf | .Macho | .Coff | .Mingw => true
  | _ => false

def finish (d : Driver) (s : State) : State :=
  (s.1, s.2 && !(decide (d = .Macho) && decide (s.1 = some true)))

private theorem llvm (d : Driver) : Driver.llvm d = ok (enabled d) := by
  cases d <;> rfl

private theorem isFatal (f : Option Bool) :
    core.option.PartialEqOption.eq core.cmp.PartialEqBool f (some true) =
      ok (decide (f = some true)) := by
  cases f with
  | none => rfl
  | some b => cases b <;> rfl

/-- The earlier GNU parse remains positional unless the caller requests
LLD semantics. Under LLVM rules, Mach-O fatal warnings override silence. -/
theorem run (d : Driver) (lld : Bool) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) :
    scan.warning_controls (argsOf ws fits) d lld =
      ok (if lld || enabled d then finish d (history d (visible d ws)) else (none, false)) := by
  obtain ⟨it, start, fold⟩ := scanAll d ws fits bound
  unfold choose test at start
  unfold CliControl.groups CliControl.project choose test act at fold
  rw [accumulated] at fold
  simp only [Option.or_none, Bool.false_or] at fold
  generalize history d (visible d ws) = s at *
  rcases s with ⟨fatal, silent⟩
  rcases it with ⟨cursor, env⟩
  cases env
  simp only [scan.warning_controls, start, bind_ok, llvm]
  cases lld <;> cases h : enabled d <;> cases silent <;>
    simp only [finish, eqDriver, isFatal, bind_ok] <;> simp <;> split_ifs <;> simp_all

end CliWarnings
