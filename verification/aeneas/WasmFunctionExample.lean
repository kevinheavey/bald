import WasmFunctionCases
import WasmFunctionIds
import WasmNamedEdges
import WasmFunctionMoves

/-! The functions and the edges of memory of `WasmFunctionCases`, for which all that the theorems about them assume holds. That the functions return is
observed: the checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types
open WasmFunctionCases (chunks lengths second)
namespace WasmFunctionExample

/-- Four imports, and one missing function. The linker makes all that it can. -/
def «prefix» : FunctionPrefix := ⟨4#u32, true, true, 0#usize, 1#u32, true, some (.Shared 8#u64), true⟩

#guard match (WasmFunctionIds.layout (core.iter.traits.collect.IntoIteratorVec Std.Usize) second chunks lengths 4#u32 false (some ()) «prefix»).match with
  | .ok _ => true
  | _ => false

/-- **The function that adapts a signature has a number, and what calls the constructors has another.** -/
theorem numbered {r} (run : WasmFunctionIds.layout (core.iter.traits.collect.IntoIteratorVec Std.Usize) second chunks lengths 4#u32 false (some ()) «prefix» = ok r) :
    ∃ x y : Std.U32, r.1.1.ctors_id = some x ∧ WasmFunctionIds.look r.2.ids (1#usize, 1#usize) = some (some y) ∧ x ≠ y := by
  have list : chunks.val = [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 1#usize)] := Slice.from_val _ _
  obtain ⟨perm, stubs, all, _⟩ := WasmFunctionIds.layout_ok (core.iter.traits.collect.IntoIteratorVec Std.Usize) second chunks (by rw [list]; decide) lengths 4#u32 false
    (some ()) (fun k => k.1 == 1#usize) (fun _ _ => rfl) (fun _ _ => rfl) «prefix» nofun rfl (by rw [list]; decide) r run
  obtain ⟨i, at_⟩ := List.getElem?_of_mem (perm.mem_iff.mpr (by rw [list]; simp : (1#usize, 1#usize) ∈ chunks.val))
  obtain ⟨y, there, _, input⟩ := all.input i _ at_
  obtain ⟨x, is, own⟩ : ∃ x, r.1.1.ctors_id = some x ∧ _ := all.constructors
  refine ⟨x, y, is, there, ?_⟩
  rintro rfl
  cases own.symm.trans input

/-- Data at 1 KiB, a stack after it, and a page of memory with 16-bit addresses. -/
def edges : Edges := ⟨1024#u64, 2000#u64, 2000#u64, 3000#u64, 3008#u64, 65536#u64, 65536#u64, 65535#u64⟩

#guard match (Edges.of edges .HeapBase).match with
  | .ok (some _) => true
  | _ => false

#guard match (Edges.of edges .HeapEnd).match with
  | .ok (some _) => true
  | _ => false

/-- **The end of memory is one after the last address, so its name stands for 0.** The heap starts where it does. -/
theorem named {a b} (first : Edges.of edges .HeapBase = ok (some a)) (last : Edges.of edges .HeapEnd = ok (some b)) : a = 3008#u64 ∧ b.val = 0 := by
  have ok_ := WasmNamedEdges.edges_ok edges 16 rfl (by decide) (by decide)
  exact ⟨ok_ .HeapBase _ first a rfl, ok_ .HeapEnd _ last b rfl⟩

/-- The numbers of the symbols of `WasmFunctionCases.file`: an import, what calls the constructors, a stub, a function of the object, and data. -/
def values : bald_wasm_memory_types.bald_wasm_values.values.SymbolValues := ⟨[[0#u64, 9#u64, 8#u64, 11#u64, 9#u64]], none⟩
def symbols : Slice (Std.Usize × Std.Usize) :=
  .from [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize), (0#usize, 4#usize)] (by simp; scalar_tac)

#guard match (ProvisionalFunctions.move_symbols ⟨9#u32, some 10#u32, 7#u32⟩ ⟨some 4#u32, some 5#u32, 0#usize, 6#u32, none, none, none, none, 0#u32⟩ 2#u32
    (.from [WasmFunctionCases.file] (by simp; scalar_tac)) symbols [[some 20#u32, some 21#u32]] values).match with
  | .ok _ => true
  | _ => false

/-- **Data at address 9 stays there,** though what calls the constructors had number 9 and moves. -/
theorem moved {w} (run : ProvisionalFunctions.move_symbols ⟨9#u32, some 10#u32, 7#u32⟩ ⟨some 4#u32, some 5#u32, 0#usize, 6#u32, none, none, none, none, 0#u32⟩ 2#u32
    (.from [WasmFunctionCases.file] (by simp; scalar_tac)) symbols [[some 20#u32, some 21#u32]] values = ok w) :
    WasmSymbolMap.look (WasmFunctionMoves.up w) (0#usize, 4#usize) = some 9#u64 := by
  have ready : WasmSymbolMap.Ready (WasmFunctionMoves.up values) := ⟨by
    intro r mem
    cases List.mem_singleton.mp mem
    change 5 ≤ _
    scalar_tac, nofun⟩
  have list : symbols.val = [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize), (0#usize, 4#usize)] := Slice.from_val _ _
  obtain ⟨_, _, kept⟩ := WasmFunctionMoves.moves_ok _ _ _ _ _ _ (by rw [list]; decide) ready w run
  refine (kept (0#usize, 4#usize) (.inr (.inl ?_))).trans ?_
  · rintro ⟨o, s, ⟨a, b⟩, kind⟩
    cases a
    cases b
    cases kind
  · rfl

#print axioms moved
#print axioms numbered
#print axioms named
end WasmFunctionExample
