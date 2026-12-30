import WasmParseCases
import WasmParseSays

/-! An object file from clang, which both linkers accept. So the theorems about Bald's parser say something: here is what Bald's object has to be. The checker runs the
parser on it as the case `WholeFunctions`, to see that it returns. -/
open Aeneas Aeneas.Std Result bald_wasm_parse
open WasmParseCases (compiled clang)
open LinkBytes (bytes)
namespace WasmParse.Example

/-- `WasmLink.repeated` without hashes, which the kernel cannot compute. -/
def again {α : Type} [BEq α] : List α → List α → Option α
  | [],_ => none
  | x::xs,seen => if seen.contains x then some x else again xs (x::seen)

theorem again_same {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (xs : List α) : WasmLink.repeated xs ∅ = again xs [] := by
  suffices ∀ (s : Std.HashSet α) l, (∀ x, s.contains x = l.contains x) → WasmLink.repeated xs s = again xs l from this ∅ [] (by simp)
  induction xs with
  | nil => intro s l _; rfl
  | cons x xs ih =>
    intro s l h
    rw [WasmLink.repeated,again,h]
    split
    · rfl
    · exact ih _ _ fun y => by rw [Std.HashSet.contains_insert,h,List.contains_cons,Bool.beq_comm]

def fields (r : Except String WasmLink.ObjectFile) : Option (List (Nat × Nat) × List (String × Nat) × List String) :=
  match r with
  | .ok f => some (f.inits,f.symbols.toList.map fun s => (s.name,s.flags),f.comdats.map (·.name))
  | .error _ => none

theorem read : fields (WasmLink.readObject "" (bytes compiled.val)) =
    some ([(65535,0)],[("_ZL5startv",2),("_Z1gv",5),("__tls_base",16),("t",260),("f",16)],["_Z1gv"]) := by
  simp only [WasmLink.readObject,WasmLink.readWritten,WasmLink.decodeObject,WasmLink.audit,again_same]
  decide +kernel

/-- Bald's object has the constructor and the group of the file. -/
theorem compiled_says {o : bald_wasm_object.object.Object} (run : parse.parse_checked "" compiled false = ok (.Ok o)) :
    (said o).constructors = [(65535,0)] ∧ (said o).comdats.map (·.1) = ["_Z1gv"] := by
  have known := read
  unfold fields at known
  split at known
  swap
  · cases known
  rename_i file found
  obtain ⟨numbers,h⟩ := object_says found (by
    have : compiled.val.length = 462 := by unfold compiled; rw [Slice.from_val,List.length_map]; decide +kernel
    rw [this]; scalar_tac) run
  simp only [Option.some.injEq,Prod.mk.injEq] at known
  refine ⟨h.constructors.trans known.1,?_⟩
  rw [← known.2.2]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : i < (said o).comdats.length
  · rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (h.comdats.1 ▸ lt)]
    exact congrArg some (h.comdats.2 i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (h.comdats.1 ▸ lt))).1
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by have := h.comdats.1; omega)]; rfl

#print axioms compiled_says
end WasmParse.Example
