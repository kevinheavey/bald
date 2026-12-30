import WasmFunctionCases
import WasmFunctionIds
import WasmNamedEdges

/-! The functions and the edges of memory of `WasmFunctionCases`, for which all that the theorems about them assume holds. That the functions return is
observed: the checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types
open WasmFunctionCases (chunks lengths second)
namespace WasmFunctionExample

/-- Four imports, and one missing function. The linker makes all that it can. -/
def «prefix» : FunctionPrefix := ⟨4#u32, true, true, 0#usize, 1#u32, true, some (.Shared 8#u64), true⟩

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

/-- **The end of memory is one after the last address, so its name stands for 0.** The heap starts where it does. -/
theorem named {a b} (first : Edges.of edges .HeapBase = ok (some a)) (last : Edges.of edges .HeapEnd = ok (some b)) : a = 3008#u64 ∧ b.val = 0 := by
  have ok_ := WasmNamedEdges.edges_ok edges 16 rfl (by decide) (by decide)
  exact ⟨ok_ .HeapBase _ first a rfl, ok_ .HeapEnd _ last b rfl⟩

#print axioms numbered
#print axioms named
end WasmFunctionExample
