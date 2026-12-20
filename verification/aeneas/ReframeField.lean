import ReframeArithmetic
import ReframeMaps

/-! Section-relative and field-relative checked arithmetic, including
absent target bodies and either possible overflow in a field address. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

def convert (x : Option Std.U64) :=
  core.option.Option.map P.Insts.CoreOpsFunctionFnOnceTupleU64NewOffset x NewOffset.constructor

theorem convert_eq (x) : convert x = ok x := by
  cases x <;> simp [convert,core.option.Option.map,
    P.Insts.CoreOpsFunctionFnOnceTupleU64NewOffset.call_once,NewOffset.constructor]

def dataOffset (s : Section) (q : OldOffset) : Result (Option NewOffset) := do
  let o ← lift (Std.U64.checked_sub q s.old.payload)
  let cf ← core.option.Try.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue d =>
    let r ← lift (Std.U64.checked_add s.new.payload d)
    convert r
  | core.ops.control_flow.ControlFlow.Break e => core.option.FromResidual.from_residual NewOffset e

theorem dataOffset_eq (s : Section) (q : OldOffset) :
    dataOffset s q = ok (moved s q) := by
  cases h : Std.U64.checked_sub q s.old.payload <;>
    simp [dataOffset,lift,h,core.option.Try.branch,core.option.FromResidual.from_residual,
      convert_eq,moved]

def fieldOffset (m : Layout) (f : Field) : Result (Option NewOffset) := do
  let o ← m.body f.body
  let cf ← core.option.Try.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue b =>
    let part ← lift (Std.U64.checked_add m.code_base b.offset)
    let step ← core.option.Try.branch part
    match step with
    | core.ops.control_flow.ControlFlow.Continue base =>
      let r ← lift (Std.U64.checked_add base f.offset)
      convert r
    | core.ops.control_flow.ControlFlow.Break e => core.option.FromResidual.from_residual NewOffset e
  | core.ops.control_flow.ControlFlow.Break e => core.option.FromResidual.from_residual NewOffset e

theorem fieldOffset_eq {m : Layout} (maps : Maps m) (f : Field) :
    fieldOffset m f ⦃ r => r.map UScalar.val =
      (exactKey m.bodies.entries f.body).bind (fun b => fieldPosition m b f) ⦄ := by
  cases found : exactKey m.bodies.entries f.body with
  | none =>
    simp [fieldOffset,lookupBody maps,found,core.option.Try.branch,
      core.option.FromResidual.from_residual]
  | some b =>
    have run : fieldOffset m f = ok (shifted m b f) := by
      cases h : Std.U64.checked_add m.code_base b.offset <;>
        simp [fieldOffset,lookupBody maps,found,core.option.Try.branch,
          core.option.FromResidual.from_residual,lift,h,convert_eq,shifted]
    simp only [run,WP.spec_ok,Option.bind_some,shift]

#print axioms move
#print axioms shift
#print axioms fieldOffset_eq

end Wasm.Reframe
