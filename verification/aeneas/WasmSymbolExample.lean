import WasmRangeCases
import WasmSymbolNumbers

/-! The symbols of `WasmRangeCases.file`, for which all that the theorems about their numbers assume holds. That the functions return is observed: the
checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_values WasmSymbolNumbers
open WasmRangeCases (file objects told)
open WasmSymbolMap (look Ready)
namespace WasmSymbolExample

/-- Only the last of four symbols has a number. -/
def values : Values := ⟨[[core.num.U64.MAX, core.num.U64.MAX, core.num.U64.MAX, 8#u64]], none⟩

theorem ready : Ready (up values) := ⟨by
  intro r mem
  cases List.mem_singleton.mp mem
  change 4 ≤ _
  scalar_tac, nofun⟩

theorem one : objects.val = [file] := Slice.from_val _ _

#guard match (number_symbols told objects (.from [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize)] (by simp; scalar_tac))
    [[some 9#u32, some 10#u32]] [[some 40#u64, some 50#u64]] () () values).match with
  | .ok (.Ok _, _) => true
  | _ => false

/-- **The caller says 5 for the first symbol, and that the last one has none.** So that keeps its 8. -/
theorem symbols {w} (run : number_symbols told objects (.from [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize)] (by simp; scalar_tac))
    [[some 9#u32, some 10#u32]] [[some 40#u64, some 50#u64]] () () values = ok (.Ok (), w)) :
    look (up w) (0#usize, 0#usize) = some 5#u64 ∧ look (up w) (0#usize, 3#usize) = some 8#u64 := by
  obtain ⟨_, each, _⟩ := symbols_ok _ _ _ _ _ _ _ ready _ run rfl
  obtain ⟨d, gets, is⟩ := each (0#usize, 0#usize) (by simp)
  obtain ⟨e, gets', is'⟩ := each (0#usize, 3#usize) (by simp)
  have first : Gets told objects [[some 9#u32, some 10#u32]] [[some 40#u64, some 50#u64]] () () (0#usize, 0#usize) (some 5#u64) :=
    ⟨file, _, ⟨by rw [one]; rfl, rfl⟩, .inl rfl⟩
  have last : Gets told objects [[some 9#u32, some 10#u32]] [[some 40#u64, some 50#u64]] () () (0#usize, 3#usize) none :=
    ⟨file, _, ⟨by rw [one]; rfl, rfl⟩, .inl rfl⟩
  rw [is, is', gets.one _ _ _ _ _ _ first, gets'.one _ _ _ _ _ _ last]
  exact ⟨rfl, rfl⟩

#guard match (number_items objects (.from [(0#usize, 0#usize), (0#usize, 3#usize)] (by simp; scalar_tac)) 2#u8 ⟨[[some 6#u32, some 7#u32, some 8#u32]]⟩ values).match with
  | .ok _ => true
  | _ => false

/-- **The global of the file is number 6,** as its first own one, after two imports. -/
theorem global {w} (run : number_items objects (.from [(0#usize, 0#usize), (0#usize, 3#usize)] (by simp; scalar_tac)) 2#u8 ⟨[[some 6#u32, some 7#u32, some 8#u32]]⟩ values = ok w) :
    ∃ x : Std.U64, look (up w) (0#usize, 3#usize) = some x ∧ x.val = 6 := by
  have item : Item objects 2#u8 (0#usize, 3#usize) 0 := ⟨file, _, ⟨by rw [one]; rfl, rfl⟩, rfl, by
    have zero : WasmRangeCases.symbol.flags = 0#u32 := rfl
    have none_ : (0#u32 &&& 16#u32 : Std.U32) = 0#u32 := by decide
    simp [bald_wasm_memory_values.bald_wasm_object.object.Symbol.undefined, zero, none_, lift], rfl⟩
  obtain ⟨_, each, _⟩ := items_ok objects _ 2#u8 ⟨[[some 6#u32, some 7#u32, some 8#u32]]⟩ ready (by
    intro r mem o s sym kind _
    simp only [Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain ⟨a, b⟩ := sym
      rw [one] at a
      cases a; cases b; cases kind
    · exact ⟨0, item⟩) w run
  obtain ⟨n, x, there, is, value⟩ := each (0#usize, 3#usize) (by simp) 0 item
  cases there
  exact ⟨x, is, value⟩

#print axioms symbols
#print axioms global
end WasmSymbolExample
