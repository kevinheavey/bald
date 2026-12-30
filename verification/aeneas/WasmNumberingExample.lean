import WasmSlotCases
import WasmSlots
import WasmOwnAddresses
import WasmSymbolMap

/-! Functions, items, symbols and missing things of `WasmSlotCases`, for which all that the theorems about numbers assume holds. That the functions
return is observed: the checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_values
open WasmSlotCases (lengths items told)
namespace WasmNumberingExample

#guard match ((do let t ← values.TableIndices.new (.from [9#u64, 1000#u64, 8#u64] (by simp; scalar_tac)) 5#u64; values.TableIndices.get t 1000#u64)).match with
  | .ok _ => true
  | _ => false

/-- **The second of three functions has the second entry.** The first is 5. -/
theorem entry {x} (run : (do let t ← values.TableIndices.new (.from [9#u64, 1000#u64, 8#u64] (by simp; scalar_tac)) 5#u64; values.TableIndices.get t 1000#u64) = ok x) :
    ∃ n : Std.U64, x = some n ∧ n.val = 6 := by
  obtain ⟨t, run, ask⟩ := PartialLoop.bound run
  obtain ⟨f, gets, s⟩ := WasmSlots.slots_ok (by simp) (by simp) t run
  obtain ⟨n, is, value⟩ := s.here 1 1000#u64 (by simp) (by simp)
  exact ⟨n, (WasmSlots.ok_inj ((gets _).symm.trans ask)).symm.trans is, by simpa using value⟩

#guard match ((do
      let a ← numbers.Entries.add ⟨alloc.vec.Vec.new Std.U64, ([] : List Std.U64)⟩ 9#u64
      let b ← numbers.Entries.add a 7#u64
      numbers.Entries.add b 9#u64)).match with
  | .ok _ => true
  | _ => false

/-- **A function that comes twice has one entry.** -/
theorem twice {c : numbers.Entries} (run : (do
      let a ← numbers.Entries.add ⟨alloc.vec.Vec.new Std.U64, ([] : List Std.U64)⟩ 9#u64
      let b ← numbers.Entries.add a 7#u64
      numbers.Entries.add b 9#u64) = ok c) : c.functions.val = [9#u64, 7#u64] := by
  obtain ⟨a, one, run⟩ := PartialLoop.bound run
  obtain ⟨b, two, three⟩ := PartialLoop.bound run
  have start : WasmSlots.Once ⟨alloc.vec.Vec.new Std.U64, ([] : List Std.U64)⟩ := ⟨by simp, by simp⟩
  obtain ⟨ha, a_⟩ := WasmSlots.add_ok start _ _ one
  obtain ⟨hb, b_⟩ := WasmSlots.add_ok ha _ _ two
  obtain ⟨_, c_⟩ := WasmSlots.add_ok hb _ _ three
  simp at a_
  simp [a_] at b_
  simpa [b_] using c_

#guard match ((do
      let t ← values.IndexedValuesU32.numbered (core.iter.traits.collect.IntoIteratorVec Std.Usize)
        (core.iter.traits.collect.IntoIteratorVec (Std.Usize × Std.Usize)) lengths items 4#u32
      let x ← values.IndexedValues.get t (1#usize, 1#usize)
      let y ← values.IndexedValues.get t (0#usize, 1#usize)
      ok (x, y))).match with
  | .ok _ => true
  | _ => false

/-- **The third of three items has number 6,** as the first has 4, and an item that isn't in the list has none. -/
theorem numbered {x y} (run : (do
      let t ← values.IndexedValuesU32.numbered (core.iter.traits.collect.IntoIteratorVec Std.Usize)
        (core.iter.traits.collect.IntoIteratorVec (Std.Usize × Std.Usize)) lengths items 4#u32
      let x ← values.IndexedValues.get t (1#usize, 1#usize)
      let y ← values.IndexedValues.get t (0#usize, 1#usize)
      ok (x, y)) = ok (x, y)) : (∃ n : Std.U32, x = some n ∧ n.val = 6) ∧ y = none := by
  obtain ⟨t, run, rest⟩ := PartialLoop.bound run
  obtain ⟨x', ask, rest⟩ := PartialLoop.bound rest
  obtain ⟨y', other, rest⟩ := PartialLoop.bound rest
  cases WasmSlots.ok_inj rest
  have list : items.val = [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 1#usize)] := Slice.from_val _ _
  obtain ⟨f, gets, here, none_⟩ := WasmSlots.numbered_ok _ _ lengths items 4#u32 items.val (by rw [list]; decide) (by rw [list]; decide)
    (fun it h => by cases WasmSlots.ok_inj h; exact .ofVec items) (fun it => rfl) t run
  obtain ⟨n, is, value⟩ := here 2 (1#usize, 1#usize) (by rw [list]; rfl)
  exact ⟨⟨n, (WasmSlots.ok_inj ((gets _).symm.trans ask)).symm.trans is, by simpa using value⟩,
    (WasmSlots.ok_inj ((gets _).symm.trans other)).symm.trans (none_ _ (by rw [list]; decide))⟩

/-- Two symbols of one object and one of another, none with a value. -/
def symbols : values.SymbolValues := ⟨[[core.num.U64.MAX, core.num.U64.MAX], [core.num.U64.MAX]], none⟩

#guard match ((do
      let (_, v) ← values.SymbolValues.insert symbols (0#usize, 1#usize) core.num.U64.MAX
      let x ← values.SymbolValues.get v (0#usize, 1#usize)
      let y ← values.SymbolValues.get v (1#usize, 0#usize)
      ok (x, y))).match with
  | .ok _ => true
  | _ => false

/-- **A symbol can have the largest number, which stands for none in the table.** -/
theorem largest {x y} (run : (do
      let (_, v) ← values.SymbolValues.insert symbols (0#usize, 1#usize) core.num.U64.MAX
      let x ← values.SymbolValues.get v (0#usize, 1#usize)
      let y ← values.SymbolValues.get v (1#usize, 0#usize)
      ok (x, y)) = ok (x, y)) : x = some core.num.U64.MAX ∧ y = none := by
  obtain ⟨⟨o, v⟩, run, rest⟩ := PartialLoop.bound run
  obtain ⟨x', ask, rest⟩ := PartialLoop.bound rest
  obtain ⟨y', other, rest⟩ := PartialLoop.bound rest
  cases WasmSlots.ok_inj rest
  have ready : WasmSymbolMap.Ready symbols := ⟨by
    intro r mem
    have : r.length ≤ 2 := by
      simp only [symbols, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> decide
    scalar_tac, nofun⟩
  obtain ⟨ready', here, others⟩ := WasmSymbolMap.insert_ok ready (0#usize, 1#usize) core.num.U64.MAX _ run
  refine ⟨(WasmSymbolMap.ok_inj ((WasmSymbolMap.get_ok ready' _).symm.trans ask)).symm.trans here,
    (WasmSymbolMap.ok_inj ((WasmSymbolMap.get_ok ready' _).symm.trans other)).symm.trans ((others _ (by decide)).trans ?_)⟩
  simp [WasmSymbolMap.look, WasmSymbolMap.at_, symbols]

/-- Two globals come from a loader. -/
def supplied : alloc.collections.btree.map.BTreeMap (Std.Usize × Std.Usize) Std.U32 alloc.alloc.Global :=
  ⟨[((0#usize, 1#usize), 0#u32), ((1#usize, 1#usize), 1#u32)], true⟩

/-- Two symbols are for the same missing thing. -/
def gone (r : WasmOwnAddresses.Ref) : Option WasmOwnAddresses.Missing := if r = (1#usize, 0#usize) ∨ r = (2#usize, 0#usize) then some (1#u8, toStr "x", none) else none

/-- Two globals of the module's own were added: 7 for a missing thing, and 8 for a symbol that is defined. -/
def globals : numbers.AddressGlobals where
  «of» := ⟨[((0#usize, 0#usize), 8#u32), ((0#usize, 1#usize), 0#u32), ((1#usize, 0#usize), 7#u32), ((1#usize, 1#usize), 1#u32)], true⟩
  missing := [((1#u8, toStr "x", none), 0#u32)]
  own := ⟨.from [(1#usize, 0#usize), (0#usize, 0#usize)] (by simp; scalar_tac)⟩
  first := 7#u32

theorem homes : WasmOwnAddresses.Homes supplied.entries gone globals := by
  have own : globals.own.val = [(1#usize, 0#usize), (0#usize, 0#usize)] := Slice.from_val _ _
  refine ⟨?_, by simp [supplied, globals], ⟨by simp [globals], ?_⟩, ?_, ?_⟩
  · simp [alloc.collections.btree.map.Ordered, globals, WasmOwnAddresses.rank]
  · intro k i mem
    obtain ⟨rfl, rfl⟩ : k = (1#u8, toStr "x", none) ∧ i = 0#u32 := by simpa [globals] using mem
    exact ⟨(1#usize, 0#usize), by rw [own]; rfl, rfl⟩
  · intro r n mem
    simp only [globals, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨1, (0#usize, 0#usize), by rw [own]; rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact .inl (by simp [supplied])
    · exact .inr ⟨0, (1#usize, 0#usize), by rw [own]; rfl, rfl, .inr ⟨_, 0#u32, rfl, by simp [globals], rfl⟩⟩
    · exact .inl (by simp [supplied])
  · intro p o at_
    rw [own] at at_
    match p with
    | 0 => cases at_; exact ⟨7#u32, by simp [globals], by simp [supplied], rfl⟩
    | 1 => cases at_; exact ⟨8#u32, by simp [globals], by simp [supplied], rfl⟩
    | p+2 => simp at at_

#guard match (numbers.AddressGlobals.add told globals (2#usize, 0#usize) (gone (2#usize, 0#usize))).match with
  | .ok _ => true
  | _ => false

/-- **Two symbols that are the same missing thing have one global,** and a defined one has another. -/
theorem addresses {g} (run : numbers.AddressGlobals.add told globals (2#usize, 0#usize) (gone (2#usize, 0#usize)) = ok g) :
    ((2#usize, 0#usize), 7#u32) ∈ g.of.entries ∧ ((2#usize, 0#usize), 8#u32) ∉ g.of.entries := by
  obtain ⟨h, _, ⟨n, mem⟩, kept⟩ := WasmOwnAddresses.address_ok told homes (2#usize, 0#usize) (gone (2#usize, 0#usize)) (fun x e => (WasmIntern.ok_inj e).symm) (by
    change 7+2+1 < _; decide) g run
  have none_ : ∀ n, ((2#usize, 0#usize), n) ∉ supplied.entries := by simp [supplied]
  have same := (h.apart mem (kept ((1#usize, 0#usize), 7#u32) (by simp [globals])) (none_ n) (by simp [supplied])).mpr
    (.inr ⟨(1#u8, toStr "x", none), rfl, rfl⟩)
  subst same
  refine ⟨mem, fun other => ?_⟩
  cases h.one mem other

#guard match (numbers.AddressGlobals.new supplied 7#u32).match with
  | .ok _ => true
  | _ => false

/-- The loader's globals alone, before any is added. -/
theorem started {g} (run : numbers.AddressGlobals.new supplied 7#u32 = ok g) : ((1#usize, 1#usize), 1#u32) ∈ g.of.entries :=
  (WasmOwnAddresses.Homes.new (tells := gone) (by simp [alloc.collections.btree.map.Ordered, supplied, WasmOwnAddresses.rank]) g run).1.kept _ (by simp [supplied])

#print axioms entry
#print axioms twice
#print axioms numbered
#print axioms largest
#print axioms addresses
#print axioms started
end WasmNumberingExample
