import ElfMap
import LoopRounds

/-! Where a link map goes. The renderer and both destinations are arbitrary, and a theorem that
does not mention one holds even if that one panics, so the code does not run it. -/
open Aeneas Aeneas.Std Result
open bald_elf_map
namespace MapDispatch

variable {Map E Part R F O : Type}

/-- Without a map, only a cross-reference table is printed, and its error is the result. -/
theorem unrequested (view : core.convert.AsRef Map (Slice Part)) (render : core.ops.function.FnOnce R Bool Map)
    (file : core.ops.function.FnOnce F (std.path.Path × Slice Part) (core.result.Result Unit E))
    (stdout : core.ops.function.FnOnce O (Slice Part) (core.result.Result Unit E))
    (lld : Bool) (table : Slice Part) (r : R) (f : F) (o : O) :
    output.dispatch_parts view render file stdout (none,false) lld table r f o =
      if table.val = [] then ok (.Ok ()) else stdout.call_once o table := by
  unfold output.dispatch_parts
  by_cases empty : table.val = []
  · simp [core.slice.Slice.is_empty,empty]
  · have some_ : core.slice.Slice.is_empty table = ok false := by simp [core.slice.Slice.is_empty,empty]
    simp only [core.option.Option.is_none,some_,bind_ok,Bool.false_eq_true,ite_false,empty]
    exact LoopRounds.returns _ _ fun out => by cases out <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If the map file cannot be written, its error is the result for both linkers, and nothing is printed. -/
theorem unwritten (view : core.convert.AsRef Map (Slice Part)) (render : core.ops.function.FnOnce R Bool Map)
    (file : core.ops.function.FnOnce F (std.path.Path × Slice Part) (core.result.Result Unit E))
    (stdout : core.ops.function.FnOnce O (Slice Part) (core.result.Result Unit E))
    (path : std.path.Path) (print lld : Bool) (table : Slice Part) (r : R) (f : F) (o : O) (map : Map) (text : Slice Part) (e : E)
    (rendered : render.call_once r lld = ok map) (seen : view.as_ref map = ok text)
    (failed : file.call_once f (path,text) = ok (.Err e)) :
    output.dispatch_parts view render file stdout (some path,print) lld table r f o = ok (.Err e) := by
  unfold output.dispatch_parts
  simp [core.option.Option.is_none,rendered,seen,failed,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A requested map is rendered once for the linker in use. The file is written first, if there is one,
and then the same text is printed, if that was asked for. The table is not printed apart. -/
theorem requested (view : core.convert.AsRef Map (Slice Part)) (render : core.ops.function.FnOnce R Bool Map)
    (file : core.ops.function.FnOnce F (std.path.Path × Slice Part) (core.result.Result Unit E))
    (stdout : core.ops.function.FnOnce O (Slice Part) (core.result.Result Unit E))
    (path : Option std.path.Path) (print lld : Bool) (table : Slice Part) (r : R) (f : F) (o : O) (map : Map) (text : Slice Part)
    (wanted : path.isSome ∨ print) (rendered : render.call_once r lld = ok map) (seen : view.as_ref map = ok text)
    (written : ∀ p, path = some p → file.call_once f (p,text) = ok (.Ok ())) :
    output.dispatch_parts view render file stdout (path,print) lld table r f o =
      if print then stdout.call_once o text else ok (.Ok ()) := by
  unfold output.dispatch_parts
  have shown : (do
      let r ← stdout.call_once o text
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok ())
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame E) residual) =
      stdout.call_once o text := LoopRounds.returns _ _ fun out => by cases out <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  cases path with
  | none =>
    cases print with
    | false => simp at wanted
    | true =>
      simp only [core.option.Option.is_none,ite_true,rendered,bind_ok,seen]
      exact shown
  | some p =>
    cases print with
    | false => simp [core.option.Option.is_none,rendered,seen,written p rfl,core.result.Result.Insts.CoreOpsTry.branch]
    | true =>
      rw [← shown]
      simp [core.option.Option.is_none,rendered,seen,written p rfl,core.result.Result.Insts.CoreOpsTry.branch]
      rfl

/-- A renderer that gives one part, files that can't be written, and a terminal that can. -/
def view : core.convert.AsRef (Slice Unit) (Slice Unit) := ⟨ok⟩
def render : core.ops.function.FnOnce Unit Bool (Slice Unit) := ⟨fun _ _ => ok (.from [()] (by simp; scalar_tac))⟩
def full : core.ops.function.FnOnce Unit (std.path.Path × Slice Unit) (core.result.Result Unit Bool) := ⟨fun _ _ => ok (.Err true)⟩
def works : core.ops.function.FnOnce Unit (std.path.Path × Slice Unit) (core.result.Result Unit Bool) := ⟨fun _ _ => ok (.Ok ())⟩
def shown : core.ops.function.FnOnce Unit (Slice Unit) (core.result.Result Unit Bool) := ⟨fun _ _ => ok (.Ok ())⟩

theorem full_disk (path : std.path.Path) (table : Slice Unit) : output.dispatch_parts view render full shown (some path,true) false table () () () = ok (.Err true) :=
  unwritten view render full shown path true false table () () () _ _ true rfl rfl rfl

theorem map_written (path : std.path.Path) (table : Slice Unit) : output.dispatch_parts view render works shown (some path,true) false table () () () = ok (.Ok ()) :=
  requested view render works shown (some path) true false table () () () _ _ (.inl rfl) rfl rfl fun _ _ => rfl

#print axioms unrequested
#print axioms unwritten
#print axioms requested
end MapDispatch
