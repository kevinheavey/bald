import GroupNotes

/-! The map of flags in `GroupPasses`, by the bytes of the names. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
namespace GroupNotes
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Key := alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)
abbrev Flags := std.collections.hash.map.HashMap Key Std.U8

/-- The bytes of a name, borrowed or not. -/
def text : Key → List Std.U8
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- The flags of a name: none if it has no entry. -/
def look (m : Flags) (n : List Std.U8) : Std.U8 := ((m.entries.find? fun e => decide (n = text e.1)).map Prod.snd).getD 0#u8

theorem slice_eq (x y : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = ok (decide (x.val = y.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have inj : List.map UScalar.val x.val = List.map UScalar.val y.val ↔ x.val = y.val :=
    ⟨fun h => (List.map_injective_iff.mpr fun _ _ => UScalar.eq_of_val_eq) h, congrArg _⟩
  congr 1
  rw [Bool.eq_iff_iff]
  simp [inj]

abbrev keys : core.cmp.Eq Key := alloc.borrow.Cow.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8) (Slice.Insts.AllocBorrowToOwnedVec (σ := σ) core.clone.CloneU8)

theorem same_key (x y : Key) : (keys (σ := σ)).partialEqInst.eq x y = ok (decide (text x = text y)) := by
  have back (v : alloc.vec.Vec Std.U8) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  cases x <;> cases y <;> refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((slice_eq _ _).trans ?_)) <;> (simp only [text, back]; congr)

/-- The first entry of a name is the one that `entry` finds. -/
theorem place_name (q : Key) (es : List (Key × Std.U8)) :
    std.collections.hash.map.place (keys (σ := σ)) q es = ok (es.findIdx? fun e => decide (text q = text e.1)) := by
  induction es with
  | nil => simp [std.collections.hash.map.place]
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    unfold std.collections.hash.map.place
    refine (Straight.pass (same_key q k) _).trans ?_
    by_cases h : text q = text k
    · simp [h, List.findIdx?_cons]
    · simp [h, ih, List.findIdx?_cons]

theorem find_set (q : List Std.U8) (w : Std.U8) (k : List Std.U8) (x : Key) (hx : text x = q) : ∀ (es : List (Key × Std.U8)) (n : Nat), es.findIdx? (fun e => decide (q = text e.1)) = some n →
    ((es.set n (x, w)).find? fun e => decide (k = text e.1)).map Prod.snd = if k = q then some w else (es.find? fun e => decide (k = text e.1)).map Prod.snd := by
  intro es
  induction es with
  | nil => intro n h; simp at h
  | cons e es ih =>
    intro n found
    rw [List.findIdx?_cons] at found
    by_cases h : q = text e.1
    · simp only [h, decide_true, ite_true, Option.some.injEq] at found
      subst found
      by_cases c : k = q
      · simp [c, hx]
      · have c' : ¬k = text e.1 := h ▸ c
        simp [c, c', hx]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at found
      obtain ⟨m, hm, rfl⟩ := found
      simp only [List.set_cons_succ, List.find?_cons]
      by_cases c : k = text e.1
      · have : ¬k = q := fun x => h (x ▸ c)
        simp [c, show ¬text e.1 = q from fun x => h x.symm]
      · simp only [c, decide_false]
        exact ih m hm

/-- **Reading and writing the flags of one name** leaves those of the others. -/
theorem entry_exact (m : Flags) (s : Slice Std.U8) : ∃ e put, m.entry (keys (σ := σ)) (.Borrowed s) = ok (e, fun e => ⟨e.entries⟩) ∧
    std.collections.hash.map.EntryAKVGlobal.or_default core.default.DefaultU8 e = ok (look m s.val, put) ∧
      ∀ w k, look ⟨(put w).entries⟩ k = if k = s.val then w else look m k := by
  obtain ⟨es⟩ := m
  cases found : es.findIdx? (fun e => decide (s.val = text e.1)) with
  | none =>
    have none_ : es.find? (fun e => decide (s.val = text e.1)) = none := by simpa using found
    refine ⟨.Vacant ⟨es, .Borrowed s⟩, fun v => .Occupied ⟨(.Borrowed s, v) :: es, 0⟩, ?_, ?_, fun w k => ?_⟩
    · unfold std.collections.hash.map.HashMap.entry
      refine (Straight.pass (place_name _ _) _).trans ?_
      rw [show (fun e : Key × Std.U8 => decide (text (.Borrowed s) = text e.1)) = fun e => decide (s.val = text e.1) from rfl, found]
    · refine (Straight.pass (x := 0#u8) rfl _).trans ?_
      simp [std.collections.hash.map.Entry.or_insert, look, none_]
    · by_cases h : k = s.val <;> simp [look, std.collections.hash.map.Entry.entries, text, h]
  | some n =>
    obtain ⟨lt, here, before⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have first : es.find? (fun e => decide (s.val = text e.1)) = some es[n] :=
      List.find?_eq_some_iff_getElem.2 ⟨here, n, lt, rfl, fun j hj => by simpa using before j hj⟩
    refine ⟨.Occupied ⟨es, n⟩, fun v => .Occupied ⟨es.set n (es[n].1, v), n⟩, ?_, ?_, fun w k => ?_⟩
    · unfold std.collections.hash.map.HashMap.entry
      refine (Straight.pass (place_name _ _) _).trans ?_
      rw [show (fun e : Key × Std.U8 => decide (text (.Borrowed s) = text e.1)) = fun e => decide (s.val = text e.1) from rfl, found]
    · refine (Straight.pass (x := 0#u8) rfl _).trans ?_
      simp [std.collections.hash.map.Entry.or_insert, look, first, List.getElem?_eq_getElem lt]
    · have key : text es[n].1 = s.val := (by simpa using here : s.val = text es[n].1).symm
      unfold look
      rw [show (std.collections.hash.map.Entry.Occupied ⟨es.set n (es[n].1, w), n⟩).entries = es.set n (es[n].1, w) from rfl, find_set _ w k _ key es n found]
      split <;> rfl
#print axioms entry_exact
end GroupNotes
