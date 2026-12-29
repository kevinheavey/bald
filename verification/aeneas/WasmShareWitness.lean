import WasmShareJoin
import WasmReachCases

/-! The worker of `WasmReachCases` keeps the contract that `work_exact` assumes, so that theorem is about something. -/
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

/-- The worker marks the function of `main`, and settles all that it marks. -/
theorem shared_walk {q : Queue} {b b' : Board} (first : bald_wasm_reachability.worker.seed board {} objects (slice [(0#usize, 0#usize)]) = ok (q, b))
    (run : bald_wasm_reachability.worker.work board b objects q = ok (true, b')) : Board.marks b' (.code (0#usize, 0#usize)) := by
  have numbered : ∀ o ∈ objects.val, Numbered o := by
    intro o mem s _ _
    simp only [objects, slice, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
  obtain ⟨seeded, queued, listed⟩ := seed_exact (F := Board.marks b) board_contract (by intro n h; cases n <;> cases h) (by rintro r ⟨_, h, _⟩; cases h)
    first fun _ h => h
  have entry : Board.marks b (.symbol (0#usize, 0#usize)) := queued (0#usize, 0#usize) (by simp [slice])
  obtain ⟨settled, owed⟩ := work_exact board_contract numbered listed run
  have done : Settled objects.val target (Board.marks b') (.symbol (0#usize, 0#usize)) := by
    rcases seeded.2 (.symbol (0#usize, 0#usize)) entry with h | ⟨r, e, h⟩
    · exact h.mono owed.grows
    · cases e; exact settled _ h
  obtain ⟨c, hc, code⟩ : ∃ c : Std.Usize, 0+c.val = 0 ∧ Board.marks b' (.code (0#usize, c)) :=
    (done main { symbol with kind := 0#u8 } rfl rfl (by simp [Undefined, symbol])).resolve_left (by simp [Loose, symbol])
  have : c = 0#usize := UScalar.eq_of_val_eq (by simpa using hc)
  exact this ▸ code

#print axioms board_contract
#print axioms shared_walk
end WasmReach.Example
