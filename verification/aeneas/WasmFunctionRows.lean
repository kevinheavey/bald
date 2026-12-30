import WasmFunctionExample
import WasmLinkCounted

/-! The numbers of functions, as the claim reads them: by an object and a function of it, as natural numbers. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types WasmFunctionIds
namespace WasmFunctionRows

abbrev Row := Nat × Nat

/-- An object and a function of it, without the sizes of machine words. -/
def rowOf (k : Key) : Row := (k.1.val, k.2.val)

theorem rowOf_inj {k q : Key} (h : rowOf k = rowOf q) : k = q := by
  injection h with a b
  exact Prod.ext (UScalar.eq_of_val_eq a) (UScalar.eq_of_val_eq b)

open Classical in
/-- The number that Bald's table has for a function. This is `item .func` of the claim's `Assigned`. A row that is no key has none. -/
noncomputable def number (ids : Table) (r : Row) : Option Nat := if h : ∃ k, rowOf k = r then (look ids h.choose).join.map (·.val) else none

theorem number_row (ids : Table) (k : Key) : number ids (rowOf k) = (look ids k).join.map (·.val) := by
  have h : ∃ q, rowOf q = rowOf k := ⟨k, rfl⟩
  unfold number
  rw [dite_eq_left h]
  exact congrArg (fun q => (look ids q).join.map (·.val)) (rowOf_inj h.choose_spec)

/-- **Exactly the functions in the list have a number,** and no two have the same. `chunks` is what the walk marked. -/
theorem rows_ok {T I F : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (front : core.ops.function.Fn F Key Bool)
    (chunks : alloc.vec.Vec Key) (once : chunks.val.Nodup) (lengths : T) (first : Std.U32) (reserved : Bool) (adapters : Option F) (adapts : Key → Bool)
    (pure_ : ∀ f k, front.call f k = ok (adapts k)) (again : ∀ f k, front.FnMutInst.call_mut f k = ok (adapts k, f)) (p : FunctionPrefix)
    (kept : reserved = true → p.ctors = true) (follows : first.val = p.imported.val+reserved.toNat)
    (room : p.imported.val+p.weak_stubs.val+chunks.val.length+6 < 2^32) :
    PartialLoop.Gives (layout inst front chunks lengths first reserved adapters p) fun r =>
      (∀ q, (number r.2.ids q).isSome = true ↔ q ∈ chunks.val.map rowOf) ∧ ∀ q s n, number r.2.ids q = some n → number r.2.ids s = some n → q = s := by
  intro r run
  obtain ⟨perm, stubs, all, nodup, _, only_⟩ := layout_ok inst front chunks once lengths first reserved adapters adapts pure_ again p kept follows room r run
  -- A row with a number is that of a function in the list.
  have key : ∀ {q n}, number r.2.ids q = some n → ∃ k x, k ∈ chunks.val ∧ q = rowOf k ∧ look r.2.ids k = some (some x) ∧ x.val = n := by
    intro q n h
    by_cases is : ∃ k, rowOf k = q
    · obtain ⟨k, rfl⟩ := is
      rw [number_row] at h
      obtain ⟨x, hx, value⟩ := Option.map_eq_some_iff.mp h
      have hx := Option.join_eq_some_iff.mp hx
      exact ⟨k, x, only_ k x hx, rfl, hx, value⟩
    · unfold number at h
      rw [dite_eq_right is] at h
      cases h
  have at_ : ∀ {k}, k ∈ chunks.val → ∃ x : Std.U32, look r.2.ids k = some (some x) ∧
      (WasmFunctionSpace.space { before p with stubs } (places r.2.chunks.val))[x.val]? = some (.input k.1.val k.2.val) := by
    intro k mem
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (perm.mem_iff.mpr mem)
    obtain ⟨x, a, _, b⟩ := all.input i k hi
    exact ⟨x, a, b⟩
  refine ⟨fun q => ⟨fun some_ => ?_, fun mem => ?_⟩, fun q s n hq hs => ?_⟩
  · obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨k, x, mem, rfl, _⟩ := key h
    exact List.mem_map.mpr ⟨k, mem, rfl⟩
  · obtain ⟨k, own, rfl⟩ := List.mem_map.mp mem
    obtain ⟨x, a, _⟩ := at_ own
    rw [number_row, a]; rfl
  · obtain ⟨k, x, mk, rfl, hk, vx⟩ := key hq
    obtain ⟨j, y, mj, rfl, hj, vy⟩ := key hs
    obtain ⟨x', a, b⟩ := at_ mk
    obtain ⟨y', a', b'⟩ := at_ mj
    cases hk.symm.trans a
    cases hj.symm.trans a'
    rw [show y.val = x.val by omega] at b'
    injection b.symm.trans b' with e
    injection e with e1 e2
    exact Prod.ext e1 e2

/-- **A function's number is its place in the list that Bald writes the bodies from,** after the imports and the linker's own functions before it. -/
theorem places_ok {T I F : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (front : core.ops.function.Fn F Key Bool)
    (chunks : alloc.vec.Vec Key) (once : chunks.val.Nodup) (lengths : T) (first : Std.U32) (reserved : Bool) (adapters : Option F) (adapts : Key → Bool)
    (pure_ : ∀ f k, front.call f k = ok (adapts k)) (again : ∀ f k, front.FnMutInst.call_mut f k = ok (adapts k, f)) (p : FunctionPrefix)
    (kept : reserved = true → p.ctors = true) (follows : first.val = p.imported.val+reserved.toNat)
    (room : p.imported.val+p.weak_stubs.val+chunks.val.length+6 < 2^32) :
    PartialLoop.Gives (layout inst front chunks lengths first reserved adapters p) fun r =>
      WasmLink.Meaning.FunctionsAt (r.2.chunks.val.map rowOf) p.imported.val (p.ctors.toNat+p.tls.toNat)
        (p.weak_stubs.val+p.data_relocs.toNat+p.action.isSome.toNat+p.global_relocs.toNat+(p.global_relocs && p.action.isSome).toNat) r.1.1.signature_prefix.val (number r.2.ids) := by
  intro r run q n h
  obtain ⟨perm, stubs, all, _, _, only_⟩ := layout_ok inst front chunks once lengths first reserved adapters adapts pure_ again p kept follows room r run
  by_cases is : ∃ k, rowOf k = q
  · obtain ⟨k, rfl⟩ := is
    rw [number_row] at h
    obtain ⟨x, hx, value⟩ := Option.map_eq_some_iff.mp h
    have hx := Option.join_eq_some_iff.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (perm.mem_iff.mpr (only_ k x hx))
    obtain ⟨y, hy, place, _⟩ := all.input i k hi
    cases hx.symm.trans hy
    refine ⟨i, by rw [List.getElem?_map, hi]; rfl, ?_⟩
    rw [← value, place, all.stubs]
    unfold WasmFunctionSpace.Before.number WasmFunctionSpace.Before.rest WasmFunctionSpace.Before.start
    simp only [before]
    split <;> omega
  · unfold number at h
    rw [dite_eq_right is] at h
    cases h

#guard match (layout (core.iter.traits.collect.IntoIteratorVec Std.Usize) WasmFunctionCases.second WasmFunctionCases.chunks WasmFunctionCases.lengths 4#u32 false
    (some ()) WasmFunctionExample.«prefix»).match with
  | .ok _ => true
  | _ => false

/-- **Function 1 of the second object has a number, and function 0 has none,** as it isn't in the list. -/
theorem read {r} (run : layout (core.iter.traits.collect.IntoIteratorVec Std.Usize) WasmFunctionCases.second WasmFunctionCases.chunks WasmFunctionCases.lengths 4#u32 false
    (some ()) WasmFunctionExample.«prefix» = ok r) : (number r.2.ids (1, 1)).isSome = true ∧ (number r.2.ids (1, 0)).isSome = false := by
  have list : WasmFunctionCases.chunks.val = [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 1#usize)] := Slice.from_val _ _
  obtain ⟨some_, _⟩ := rows_ok (core.iter.traits.collect.IntoIteratorVec Std.Usize) WasmFunctionCases.second WasmFunctionCases.chunks (by rw [list]; decide)
    WasmFunctionCases.lengths 4#u32 false (some ()) (fun k => k.1 == 1#usize) (fun _ _ => rfl) (fun _ _ => rfl) WasmFunctionExample.«prefix» nofun rfl (by rw [list]; decide) r run
  rw [list] at some_
  exact ⟨(some_ (1, 1)).mpr (by simp [rowOf]), by
    have := mt (some_ (1, 0)).mp (by simp [rowOf])
    simpa using this⟩

#print axioms rows_ok
/-- **A function that has a number is in the list of all functions,** and its number is above the four imports. -/
theorem placed {r} (run : layout (core.iter.traits.collect.IntoIteratorVec Std.Usize) WasmFunctionCases.second WasmFunctionCases.chunks WasmFunctionCases.lengths 4#u32 false
    (some ()) WasmFunctionExample.«prefix» = ok r) : ∃ n, number r.2.ids (1, 1) = some n ∧ 4 < n := by
  have list : WasmFunctionCases.chunks.val = [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 1#usize)] := Slice.from_val _ _
  obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp (read run).1
  obtain ⟨q, _, value⟩ := places_ok (core.iter.traits.collect.IntoIteratorVec Std.Usize) WasmFunctionCases.second WasmFunctionCases.chunks (by rw [list]; decide)
    WasmFunctionCases.lengths 4#u32 false (some ()) (fun k => k.1 == 1#usize) (fun _ _ => rfl) (fun _ _ => rfl) WasmFunctionExample.«prefix» nofun rfl (by rw [list]; decide) r run
    _ _ h
  have : WasmFunctionExample.«prefix».imported.val = 4 := rfl
  have own : WasmFunctionExample.«prefix».ctors.toNat+WasmFunctionExample.«prefix».tls.toNat = 2 := rfl
  refine ⟨n, h, ?_⟩
  split at value <;> omega

#print axioms places_ok
#print axioms placed
#print axioms read
end WasmFunctionRows
