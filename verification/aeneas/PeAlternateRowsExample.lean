import PeAlternateRows
import PeBindExamples

/-! The alternate names of `PeBindExamples` with the test that the collector really passes along, `is_known`: a pointer leads to a definition by way of a name that
gives way too, and its row stays. One leads nowhere, and its row goes. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
open PeWalkCases (byte pointer links)
open PeNameChains (Leads)
open PeBindRows PeBindExamples PeAlternateRows
open PeParts (spelled)
open PeLink.Meaning (Lookup)
namespace PeAlternateRowsExample
set_option linter.unusedSimpArgs false

/-- `is_known` for the tables of `links`. -/
def ask (n : Slice Std.U8) : Result Bool := bald_pe_gc_bindings.is_known n links.definitions links.weak links.imports
def test : core.ops.function.Fn Unit (Slice Std.U8) Bool where
  FnMutInst := {
    FnOnceInst := ⟨fun _ n => ask n⟩
    call_mut := fun _ n => do
      let r ← ask n
      ok (r, ()) }
  call _ n := ask n

/-- It always returns. -/
theorem asks (n : Slice Std.U8) : ∃ r, test.call () n = ok r ∧ bald_pe_gc_bindings.is_known n links.definitions links.weak links.imports = ok r := by
  suffices ∃ r, bald_pe_gc_bindings.is_known n links.definitions links.weak links.imports = ok r from this.imp fun _ h => ⟨h, h⟩
  have has {V : Type} (m : PeNameChains.Map (Slice Std.U8) V) (k) : std.collections.hash.map.HashMap.contains_key (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8))
      (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k = ok (look m k).isSome := by
    unfold std.collections.hash.map.HashMap.contains_key
    rw [show std.collections.hash.map.search _ _ k m.entries = _ from in_names m k]
    simp
  obtain ⟨o, cut⟩ : ∃ o, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 6#usize) core.cmp.PartialEqU8 n
      (Array.make 6#usize [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8]) = ok o := ⟨_, core.slice.Slice.strip_prefix_u8 _ _ _ _ rfl⟩
  have defined : bald_pe_names.names.NameMap.contains_key bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy links.definitions.names n =
    ok (links.definitions.names (n.val.map (·.val))).isSome := rfl
  unfold bald_pe_gc_bindings.is_known
  simp only [cut, bind_ok, lift, defined, has]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem one_ : ask (byte 1) = ok true := by
  obtain ⟨r, h, is⟩ := asks (byte 1)
  cases (known_exact is).mpr (.inl rfl)
  exact h

/-- Nothing else defines these. -/
theorem none_ {n : Slice Std.U8} (short : n.val.length = 1) (names : links.definitions.names (n.val.map (·.val)) = none) (weak : look links.weak n = none)
    (imports : look links.imports n = none) : ask n = ok false := by
  obtain ⟨r, h, is⟩ := asks n
  cases r with
  | false => exact h
  | true =>
    rcases (known_exact is).mp rfl with h | h | ⟨p, h | ⟨rfl, _⟩, some_⟩
    · have := ok_injective (show ok (links.definitions.names (n.val.map (·.val))).isSome = ok true from h)
      rw [names] at this; cases this
    · rw [weak] at h; cases h
    · rw [h] at short; simp at short
    · rw [imports] at some_; cases some_
theorem five : ask (byte 5) = ok false := none_ (by decide) (by decide) (by decide) (by decide)
theorem six : ask (byte 6) = ok false := none_ (by decide) (by decide) (by decide) (by decide)

theorem step_ (k : Slice Std.U8) (r : Bool) (h : ask k = ok r) : step test () pointers k = ok (if r then .Err true else match look pointers k with | some m => .Ok m | none => .Err false) := by
  unfold step bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool.call
  simp only [uncurry_apply_pair]
  rw [show test.call () k = ok r from h]
  simp only [bind_ok]
  cases r
  · rw [show std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) pointers k = ok (look pointers k) from
      in_names pointers k]
    cases look pointers k <;> simp [core.option.Option.copied, core.option.Option.ok_or]
  · simp

theorem leads1 : Leads (step test () pointers) 0 (byte 1) true := .stop (step_ _ true one_)
theorem leads5 : Leads (step test () pointers) 1 (byte 5) true :=
  .go ((step_ _ false five).trans (by rw [show look pointers (byte 5) = some (byte 1) by decide]; rfl)) leads1
theorem leads6 : Leads (step test () pointers) 0 (byte 6) false :=
  .stop ((step_ _ false six).trans (by rw [show look pointers (byte 6) = none by decide]; rfl))

theorem drops : ∃ out, bald_pe_gc_bindings.drop_dead_pointers test pointers () = ok out := by
  refine drops_few (by decide) fun p mem => ?_
  simp only [show pointers.entries = [(pointer 3, byte 5), (pointer 4, byte 6), (byte 5, byte 1)] from rfl, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, _, leads5, by decide⟩
  · exact ⟨_, _, leads6, by decide⟩
  · exact ⟨_, _, leads1, by decide⟩

/-- **The pointer that leads on keeps its row**, and the other doesn't. -/
theorem kept : ∃ out, bald_pe_gc_bindings.drop_dead_pointers test pointers () = ok out ∧ look out (pointer 3) = some (byte 5) ∧ look out (pointer 4) = none := by
  obtain ⟨out, run⟩ := drops
  have keys : (pointers.entries.map Prod.fst).Nodup := by decide
  let b : bald_pe_gc_bindings.Bindings (σ := Unit) := { links with alternate := out }
  let T : Lookup := { tables with alternate := fun s => (row out s).map (spelled ·.val) }
  have right : PeBindSearch.Tables b T := ⟨same.definition, same.weak, fun n o h => by
    rw [in_names] at h
    cases ok_injective h
    simp only [T, row_look]
    rfl, same.pointer, same.code⟩
  have stays := keeps_pairs right (fun n => ⟨_, rfl, rfl⟩) keys run asks (pairs := fun s => (row pointers s).map (spelled ·.val)) (fun N m h => by
      obtain ⟨v, some_, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp some_
      exact ⟨e.1, e.2, List.mem_of_find?_eq_some found, (by simpa using List.find?_some found : N = _).symm, rfl⟩)
    (spelled (pointer 3).val) (spelled (byte 5).val) (by rw [row_look, show look pointers (pointer 3) = some (byte 5) by decide]; rfl)
    (.on (m := spelled (byte 1).val) (by rw [row_look, show look pointers (byte 5) = some (byte 1) by decide]; rfl) (.here fun open_ => by
      have no : tables.definition (spelled (byte 1).val) = none := open_.definition
      simp only [tables, codes, show links.definitions.names ((byte 1).val.map (·.val)) = some (.Section (PeWalkCases.ref 1 5) 0#u32) from rfl, Option.map_some] at no
      cases no))
  have look3 : look out (pointer 3) = some (byte 5) := by
    have stays : (row out (spelled (pointer 3).val)).map (spelled ·.val) = _ := stays
    rw [row_look] at stays
    obtain ⟨v, is, e⟩ := Option.map_eq_some_iff.mp stays
    rw [is, show v = byte 5 from (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj e)]
  refine ⟨out, run, look3, ?_⟩
  cases h : look out (pointer 4) with
  | none => rfl
  | some v =>
    obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have name_ : pointer 4 = e.1 := by simpa using List.find?_some found
    obtain ⟨mem, ends⟩ := (drop_exact keys run e).mp (List.mem_of_find?_eq_some found)
    obtain ⟨i, leads⟩ := ends (name_ ▸ ⟨[4#u8], by decide⟩)
    have : e.2 = byte 6 := one_value keys (show (pointer 4, byte 6) ∈ pointers.entries by decide) (show (pointer 4, e.2) ∈ _ by rw [name_]; exact mem)
    rw [this] at leads
    exact absurd (leads.unique leads6).2 (by decide)

#print axioms kept
end PeAlternateRowsExample
