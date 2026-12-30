import WasmSlotCases
import WasmSlots
import WasmLinkCounted

/-! The numbers of globals and tags, as the claim reads them. Bald's table goes by keys of machine words, and the claim's records by natural numbers. -/
open Aeneas Aeneas.Std Result bald_wasm_values
open WasmLink.Meaning (Counted Row)
namespace WasmNumberRows

abbrev Key := Std.Usize × Std.Usize

/-- An object and an item of it, without the sizes of machine words. -/
def rowOf (k : Key) : Row := (k.1.val, k.2.val)

theorem rowOf_inj {k q : Key} (h : rowOf k = rowOf q) : k = q := by
  injection h with a b
  exact Prod.ext (UScalar.eq_of_val_eq a) (UScalar.eq_of_val_eq b)

open Classical in
/-- What a table by keys has for a row. A row that is no key has nothing. -/
noncomputable def number (f : Key → Option Std.U32) (r : Row) : Option Nat := if h : ∃ k, rowOf k = r then (f h.choose).map (·.val) else none

theorem number_row (f : Key → Option Std.U32) (k : Key) : number f (rowOf k) = (f k).map (·.val) := by
  have h : ∃ q, rowOf q = rowOf k := ⟨k, rfl⟩
  unfold number
  rw [dite_eq_left h]
  exact congrArg (fun q => (f q).map (·.val)) (rowOf_inj h.choose_spec)

/-- **Items that `numbered` counts are counted as the claim's records say,** so `Assigned.Lists` has `global` and `tag` from it. -/
theorem counted_ok {T I Q J : Type} (sizes : core.iter.traits.collect.IntoIterator T Std.Usize I) (inst : core.iter.traits.collect.IntoIterator Q Key J)
    (lengths : T) (items : Q) (first : Std.U32) (xs : List Key) (once : xs.Nodup) (room : first.val+xs.length < 2^32)
    (walks : ∀ it, inst.into_iter items = ok it → inst.iteratorInst.Yields it xs)
    (counts : ∀ it, inst.iteratorInst.enumerate it = ok ⟨it, 0#usize⟩) :
    PartialLoop.Gives (values.IndexedValuesU32.numbered sizes inst lengths items first) fun t => ∃ f : Key → Option Std.U32,
      (∀ k, values.IndexedValues.get t k = ok (f k)) ∧ Counted (xs.map rowOf) first.val (number f) := by
  intro t run
  obtain ⟨f, gets, here, none_⟩ := WasmSlots.numbered_ok sizes inst lengths items first xs once room walks counts t run
  refine ⟨f, gets, ⟨fun i r at_ => ?_, fun r out => ?_⟩⟩
  · rw [List.getElem?_map] at at_
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨x, is, value⟩ := here i k hk
    rw [number_row, is, Option.map_some, value]
  · unfold number
    split
    next h =>
      obtain ⟨k, rfl⟩ := id h
      rw [none_ _ fun mem => out ?_]; rfl
      rw [show h.choose = k from rowOf_inj h.choose_spec] at mem
      exact List.mem_map.mpr ⟨k, mem, rfl⟩
    · rfl

#guard match (values.IndexedValuesU32.numbered (core.iter.traits.collect.IntoIteratorVec Std.Usize)
    (core.iter.traits.collect.IntoIteratorVec Key) WasmSlotCases.lengths WasmSlotCases.items 4#u32).match with
  | .ok _ => true
  | _ => false

/-- **The third of three items is number 6 by its row,** and a row beyond the list has no number. -/
theorem read {t} (run : values.IndexedValuesU32.numbered (core.iter.traits.collect.IntoIteratorVec Std.Usize)
    (core.iter.traits.collect.IntoIteratorVec Key) WasmSlotCases.lengths WasmSlotCases.items 4#u32 = ok t) :
    ∃ f : Key → Option Std.U32, (∀ k, values.IndexedValues.get t k = ok (f k)) ∧ number f (1, 1) = some 6 ∧ number f (7, 0) = none := by
  have list : WasmSlotCases.items.val = [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 1#usize)] := Slice.from_val _ _
  obtain ⟨f, gets, c⟩ := counted_ok _ _ WasmSlotCases.lengths WasmSlotCases.items 4#u32 WasmSlotCases.items.val (by rw [list]; decide) (by rw [list]; decide)
    (fun it h => by cases WasmSlots.ok_inj h; exact .ofVec WasmSlotCases.items) (fun it => rfl) t run
  rw [list] at c
  exact ⟨f, gets, c.here 2 (1, 1) rfl, c.other (7, 0) (by simp [rowOf])⟩

#print axioms counted_ok
#print axioms read
end WasmNumberRows
