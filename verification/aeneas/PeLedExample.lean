import PeLed
import PeLedCases
import RunForward

/-! The object of `PeLedCases` has what the theorems of `PeLed` assume. -/
open Aeneas Aeneas.Std Result bald_pe_comdat RunForward PeLedCases
namespace PeLedExample
set_option linter.unusedSimpArgs false

/-- The leaders of the three sections: symbol 3, none, and a static one. -/
def table : alloc.vec.Vec (Std.U32 × Bool) := ⟨slice [(3#u32, false), (core.num.U32.MAX, false), (core.num.U32.MAX, true)]⟩

theorem blank : alloc.vec.from_elem_global (core.clone.CloneTuple2 core.clone.CloneU32 core.clone.CloneBool) (core.num.U32.MAX, false) 3#usize =
    ok ⟨slice [(core.num.U32.MAX, false), (core.num.U32.MAX, false), (core.num.U32.MAX, false)]⟩ := by
  obtain ⟨v, run, val, _⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneTuple2 core.clone.CloneU32 core.clone.CloneBool)
    (core.num.U32.MAX, false) 3#usize (by simp [core.clone.CloneTuple2, core.clone.CloneTuple2.clone, core.clone.CloneU32, core.clone.CloneBool]))
  rw [run]
  exact congrArg ok (alloc.vec.Vec.ext _ _ (val.trans (Slice.from_val _ _).symm))

theorem got_from {α : Type} {l : List α} {h} {i : Std.Usize} : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) (.from l h) i =
    ok (l[i.val]?, fun z => .from (match z with | none => l | some x => l.set i.val x) (by cases z <;> simpa using h)) := by
  refine congrArg ok (Prod.ext (by simp) (funext fun z => ?_))
  apply Slice.ext
  cases z with
  | none => simp [PeLed.set_nothing]
  | some x => simp [PeLed.set_one]
theorem cast_ {a : Std.I32} {b : Std.Usize} (small : 0 ≤ a.val ∧ a.val < 2^31) (is : a.val = b.val) : IScalar.hcast .Usize a = b := by
  have wide : 2^32 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide
  obtain ⟨z, hz, e⟩ := Straight.result (IScalar.hcast_inBounds_spec .Usize a ⟨small.1, by
    have : (UScalar.max .Usize : Int) = 2^System.Platform.numBits - 1 := by simp [UScalar.max]
    have wide : (2^32 : Int) ≤ 2^System.Platform.numBits := by exact_mod_cast wide
    omega⟩)
  cases ok_injective hz
  exact UScalar.eq_of_val_eq (by omega)
where ok_injective {x y : Std.Usize} (h : ok x = ok y) : x = y := by simpa using h
theorem cast1 : IScalar.hcast .Usize 1#i32 = 1#usize := cast_ (by decide) (by simp)
theorem cast2 : IScalar.hcast .Usize 2#i32 = 2#usize := cast_ (by decide) (by simp)
theorem cast3 : IScalar.hcast .Usize 3#i32 = 3#usize := cast_ (by decide) (by simp)

theorem some_symbol {h} : (num .U32 3 h != core.num.U32.MAX) = true := by
  refine bne_iff_ne.mpr fun e => ?_
  have := congrArg UScalar.val e
  simp [core.num.U32.MAX, U32.rMax] at this

theorem top : Key.SECTION = ok 0x80000000#u32 := by
  obtain ⟨t, h, e⟩ : ∃ t : Std.U32, Key.SECTION = ok t ∧ t.bv = 0x80000000#32 := ⟨_, by unfold Key.SECTION; rfl, by decide⟩
  rw [h]
  exact congrArg ok (UScalar.eq_of_val_eq (congrArg BitVec.toNat e))
theorem or1 {h} : num .U32 1 h ||| 0x80000000#u32 = 0x80000001#u32 := UScalar.eq_of_val_eq (by simp)

/-- `led` for one definition of the object. -/
macro "led_runs" : tactic => `(tactic|
  forward [↓blank, ↓top, or1, massert, got_from, cast1, cast2, cast3, some_symbol, bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL, Discriminant.read_discriminant,
    bald_coff_index.comdats.Leader.read_discriminant, LeaderSelection.read_discriminant, definition, object, symbol, note, calls, entry, header, xdata, slice, table])

set_option maxRecDepth 100000 in
/-- The definition of the function makes the table. -/
theorem ran : ∃ r, led note object (definition 0#u32) none () = ok (r, some table, ()) := by
  refine ⟨?r, ?_⟩
  case r => exact .Ok (.Leader 3#u32 ⟨.Any, .repeat _ 0#u8⟩)
  led_runs

set_option maxRecDepth 100000 in
/-- That of the unwind data finds no leader there. -/
theorem ran' : led note object (definition 1#u32) (some table) () = ok (.Ok (.Leader 0x80000001#u32 ⟨.Any, .repeat _ 0#u8⟩), some table, ()) := by
  led_runs

/-- Its section has only its own definition. -/
theorem alone : PeLed.Alone object 1 := by
  intro m h
  cases PeLed.ok_injective h
  refine ⟨fun f => f = object.symbols, rfl, ?_⟩
  rintro f i y f' rfl call
  have call : (do let y ← entry (α := bald_coff_types.Symbol) object.symbols i; ok (y, object.symbols)) = ok (y, f') := call
  obtain ⟨y', at_, call⟩ := PartialLoop.bound call
  cases PeLed.ok_injective call
  refine ⟨rfl, ?_⟩
  unfold entry at at_
  generalize i.val = n at at_
  match n with
  | 0 | 1 | 2 | 3 | 4 => cases PeLed.ok_injective at_; decide
  | _+5 => simp [object] at at_

/-- **So the unwind data has a group with its own name**, though the table was there before. -/
theorem follows_own : follows_suffix object xdata (some (.Leader 0x80000001#u32 ⟨.Any, .repeat _ 0#u8⟩)) = ok true :=
  PeLed.unled_follows (.next .start ran.choose_spec) ran' rfl alone (by decide) (si := 1#usize) (by simp [definition]) rfl
    (by rw [xdata, slice, Slice.from_val]; decide) (by rw [xdata, slice, Slice.from_val]; decide)

#print axioms follows_own
end PeLedExample
