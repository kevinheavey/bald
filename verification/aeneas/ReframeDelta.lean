import ReframeMaps
import ReframeSearch
import OverflowMode

/-! The body-relative displacement is computed only for a predecessor.
Rust adds it only inside the old span. State the address-space premise
for those unchecked additions separately from the map invariants. -/
open Aeneas Aeneas.Std Result reframe OverflowMode
namespace Wasm.Reframe

def Fits (m : Layout) :=
  ∀ e ∈ m.bodies.entries, m.code_base.val + e.2.offset.val + e.2.old_span.val ≤ 2^64

def fallback (m : Layout) (q : OldOffset) : Option Nat :=
  (preceding m q).bind fun (k,b) =>
    let d := q.val - k.val
    if d < b.old_span.val then some (m.code_base.val + b.offset.val + d) else none

abbrev Minus := Std.U64 → Std.U64 → Result Std.U64

def Exact (sub : Minus) :=
  ∀ x y, y.val ≤ x.val → ∃ z, sub x y = ok z ∧ z.val = x.val - y.val

theorem checked : Exact (fun x y => x - y) := by
  intro x y le
  obtain ⟨z,h,eq,_⟩ := returned (UScalar.sub_spec (x := x) (y := y) le)
  exact ⟨z,h,eq⟩

theorem wrapping : Exact (fun x y => lift (Std.U64.wrapping_sub x y)) := by
  intro x y le
  obtain ⟨z,h,eq⟩ := checked x y le
  exact ⟨z,by simp only [lift,sub64 h],eq⟩

abbrev delayed := Layout.offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleNewOffset

attribute [local simp] lift in
theorem relocate (m : Layout) (b : Body) (d : Std.U64)
    (small : m.code_base.val + b.offset.val + d.val < 2^64) :
    ∃ y, delayed.call_once (m,b,d) () = ok y ∧ y.val = m.code_base.val + b.offset.val + d.val := by
  obtain ⟨x,first,hx⟩ := returned (UScalar.add_spec (x := m.code_base) (y := b.offset) (by scalar_tac))
  obtain ⟨y,second,hy⟩ := returned (UScalar.add_spec (x := x) (y := d) (by scalar_tac))
  refine ⟨y,?_,by omega⟩
  dsimp [Layout.offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleNewOffset.call_once]
  simp [add64 first,add64 second]

def viaBody (sub : Minus) (m : Layout) (q : OldOffset) : Result (Option NewOffset) := do
  let o ← m.preceding q
  let cf ← core.option.Try.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (start, body) := p
    let delta ← sub q start
    core.bool.Bool.then delayed (delta < body.old_span) (m,body,delta)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.FromResidual.from_residual NewOffset residual

theorem viaPrevious {sub : Minus} (correct : Exact sub) {m : Layout}
    (maps : Maps m) (fits : Fits m) (q : OldOffset) :
    viaBody sub m q ⦃ v => v.map UScalar.val = fallback m q ⦄ := by
  cases prev : preceding m q with
  | none =>
    simp [viaBody,lookupPrevious maps,prev,core.option.Try.branch,
      core.option.FromResidual.from_residual,fallback]
  | some p =>
    obtain ⟨k,b⟩ := p
    obtain ⟨mem,le⟩ := previousBound prev
    obtain ⟨d,run,eq⟩ := correct q k le
    simp only [viaBody,lookupPrevious maps,prev,bind_ok,core.option.Try.branch,
      core.bool.Bool.then,decide_eq_true_eq,fallback,Option.bind_some,← eq]
    by_cases inside : d.val < b.old_span.val
    · have room := fits (k,b) mem
      obtain ⟨y,call,rel⟩ := relocate m b d (by simp only at room; omega)
      change Layout.offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleNewOffset.call_once
        (m,b,d) () = ok y at call
      simp [run,inside,call,rel]
    · simp [run,inside]

#print axioms relocate
#print axioms viaPrevious

end Wasm.Reframe
