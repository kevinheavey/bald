import WasmShareJoin
import WasmReachCases

/-! The worker of `WasmReachCases` keeps the contract that `work_exact` assumes. `WasmShareLink` runs it. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach.Example
open WasmReachCases

/-- What the worker has marked. Nothing was marked before, so it was the first for all of it. -/
def Board.marks (b : Board) : Node → Prop
  | .symbol r => r ∈ b.symbols
  | .code r => r ∈ b.code
  | .data r => r ∈ b.data
  | .global r => r ∈ b.globals
  | .tag r => r ∈ b.tags

def Board.gave (b : Board) (r : WasmReach.Ref) : Prop := ∃ l ∈ b.sent, r ∈ l

private theorem seen {l : List WasmReach.Ref} {r k : WasmReach.Ref} : k = r ∨ k ∈ l ↔ k ∈ l ∨ r ∉ l ∧ k = r := by
  by_cases h : r ∈ l
  · simp only [h, not_true, false_and, or_false]
    exact ⟨fun x => x.elim (fun e => e ▸ h) id, .inr⟩
  · simp [h, or_comm]

theorem board_contract : Contract board target Board.marks Board.marks Board.gave where
  resolve _ _ _ h := (ok_inj h).symm
  symbol w r b w' h := by
    cases ok_inj h
    refine ⟨List.mem_cons_self, fun k m => ?_, rfl, fun k => ?_⟩ <;> cases k <;> simp_all [Board.marks]
    exact seen
  code w r b w' h := by
    cases ok_inj h
    refine ⟨List.mem_cons_self, fun k m => ?_, rfl, fun k => ?_⟩ <;> cases k <;> simp_all [Board.marks]
    exact seen
  data w r b w' h := by
    cases ok_inj h
    refine ⟨List.mem_cons_self, fun k m => ?_, rfl, fun k => ?_⟩ <;> cases k <;> simp_all [Board.marks]
    exact seen
  global w r b w' h := by
    cases ok_inj h
    refine ⟨List.mem_cons_self, fun k m => ?_, rfl, fun k => ?_⟩ <;> cases k <;> simp_all [Board.marks]
    exact seen
  tag w r b w' h := by
    cases ok_inj h
    refine ⟨List.mem_cons_self, fun k m => ?_, rfl, fun k => ?_⟩ <;> cases k <;> simp_all [Board.marks]
    exact seen
  split w b w' h := by cases ok_inj h; exact ⟨fun k m => by cases k <;> exact m, rfl, rfl⟩
  spawn w batch w' h := by
    cases ok_inj h
    refine ⟨fun k m => by cases k <;> exact m, by funext k; cases k <;> rfl, fun r => ?_⟩
    simp [Board.gave, or_comm]

#print axioms board_contract
end WasmReach.Example
