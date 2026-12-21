import CliControlShipped
import CliValidateRefines
import CliControlFold
import CliWarningNames

/-! Warning toggles use the selected driver's exact validation rules
on the visible heads, including the shipped option tables. -/
open Aeneas Aeneas.Std Result CliStartup CliNumeric bald_driver_options
namespace CliWarnings

local instance : CliWidths.Tables CliShipped.Release := CliShipped.released
local instance : scan.Arity Unit := CliWidths.implementation

/-- Adapt the two extractions of the same Rust validation result. -/
@[instance_reducible]
def validation : Validation Unit where
  check d w := do
    let v ← CliWidths.validate (CliWidths.convert d) w
    ok (v.map fun m => ⟨m.short_joined⟩)

local instance : Validation Unit := validation

def accepted (d : Driver) (w : Str) : Bool :=
  (CliWidths.Check.verdict (CliWidths.convert d) w).isSome

def wanted (d : Driver) (w : Str) : Bool := (fatal d w).isSome || quiet d w

def visible (d : Driver) (ws : List String) : List Str :=
  (CliControl.heads (width CliWidths.table d) (wanted d ∘ word) ws).map word

abbrev State := Option Bool × Bool

def update (d : Driver) (s : State) (w : Str) : State :=
  if accepted d w then ((fatal d w).or s.1, s.2 || quiet d w) else s

abbrev choose := scan.warning_controls.closure_2.Insts.CoreOpsFunctionFnOnceTupleDriver
abbrev test := scan.warning_controls.closure_1.Insts.CoreOpsFunctionFnTupleShared5StrBool
abbrev act :=
  scan.warning_controls.closure_3.Insts.CoreOpsFunctionFnMutPairPairOptionBoolBoolShared2StrPairOptionBoolBool

theorem readWanted (d : Driver) (w : Str) : test.call (d,d) w = ok (wanted d w) := by
  change scan.warning_controls.closure_1.Insts.CoreOpsFunctionFnTupleShared5StrBool.call (d,d) w = _
  unfold scan.warning_controls.closure_1.Insts.CoreOpsFunctionFnTupleShared5StrBool.call
  simp [readFatal, wanted, core.option.Option.is_some]
  cases fatal d w <;> simp [readQuiet]

theorem applyOne (d : Driver) (w : Str) (valid : AsciiEdges w) (s : State) :
    act.call_mut (d,d) (s,w) = ok (update d s w, (d,d)) := by
  have check : validate d w =
      ok ((CliWidths.Check.verdict (CliWidths.convert d) w).map fun (m : CliWidths.Matched) => Matched.mk m.short_joined) := by
    change (do let v ← CliWidths.validate (CliWidths.convert d) w
               ok (v.map fun (m : CliWidths.Matched) => Matched.mk m.short_joined)) = _
    rw [CliWidths.Check.classify _ w valid]
    exact bind_ok _ _
  rcases s with ⟨old,silent⟩
  simp [
    scan.warning_controls.closure_3.Insts.CoreOpsFunctionFnMutPairPairOptionBoolBoolShared2StrPairOptionBoolBool.call_mut,
    check, update, accepted, core.option.Option.is_some, readFatal, core.option.Option.or, readQuiet]
  by_cases h : (CliWidths.Check.verdict (CliWidths.convert d) w).isSome = true <;> simp [h] <;> rfl

theorem scanAll (d : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) :
    ∃ it, scan.controls choose test (argsOf ws fits) d (d,d) = ok it ∧
      bald_driver_options.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.fold
        CliControl.groups (CliControl.project choose test) act it (none,false) (d,d) =
          ok ((visible d ws).foldl (update d) (none,false)) := by
  obtain ⟨it, start, trace⟩ := CliShipped.controls choose test d (d,d) ws fits d (wanted d) bound
    (fun _ => rfl) (fun x _ => readWanted d _)
  refine ⟨it, start, trace.fold act (d,d) (update d) (none,false) ?_⟩
  intro w mem s
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact applyOne d _ (edges x) s

end CliWarnings
