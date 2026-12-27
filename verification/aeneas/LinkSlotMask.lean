import LinkSlotLookup

/-! Project the global GC bitmap from the translated resolution. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types

namespace LinkReference.Slots
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem bit (n k : Nat) :
    (n &&& 2^k != 0) = n.testBit k := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,Ne,Nat.eq_iff_testBit_eq (n := n &&& 2^k) (m := 0), Nat.testBit_and,
    Nat.testBit_two_pow,Nat.zero_testBit]
  constructor
  · intro h
    by_contra t
    apply h
    intro i
    by_cases e : k = i
    · subst i
      simpa using t
    · simp [e]
  · intro t h
    have := h k
    simp [t] at this

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private theorem filter (wide : Bool) (id : GlobalId) (x : Std.U64) :
    global_slot.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once
      wide false id x = ok (x.val.testBit ((index id).val % 64)) := by
  obtain ⟨i,rem,val⟩ := returned (UScalar.rem_spec (index id) (y := 64#usize) (by decide))
  change i.val = (index id).val % 64 at val
  have lt : i.val < 64 := by rw [val]; exact Nat.mod_lt _ (by decide)
  obtain ⟨b,shift,mask,bv⟩ := returned (Std.U64.ShiftLeft_spec 1#u64 i lt)
  -- The unchecked shift casts the remainder to u32 and masks it again.
  have cast : (UScalar.cast .U32 i : Std.U32).val = i.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have wrap : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 i) = b := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change (1#u64 : Std.U64).bv <<< ((UScalar.cast .U32 i : Std.U32).val % 64) = b.bv
    rw [cast,Nat.mod_eq_of_lt lt,bv]
  have bits : b.val = 2^i.val := by
    rw [U64.size,U64.numBits] at mask
    change b.val = (1 <<< i.val : Nat) % 2^64 at mask
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) lt)] at mask
    exact mask
  simp [global_slot.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once,
    GlobalId.impl.index,show UScalar.cast .Usize id = index id from rfl,rem,And.intro shift wrap,
    lift,← bit]
  apply Bool.eq_iff_iff.mpr
  simp [bits,val]

def swept (c : FileSymbolContext) (id : GlobalId) : Bool :=
  c.resolution.gc_dead_globals.val[(index id).val / 64]?.any fun x =>
    x.val.testBit ((index id).val % 64)

theorem mask (wide : Bool) (c : FileSymbolContext) (id : GlobalId) (q : Std.Usize)
    (val : q.val = (index id).val / 64) :
    core.option.Option.is_some_and
      (global_slot.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool wide false)
      c.resolution.gc_dead_globals.val[q.val]? id = ok (swept c id) := by
  rw [swept,← val]
  cases c.resolution.gc_dead_globals.val[q.val]? with
  | none => rfl
  | some x => exact filter wide id x

end LinkReference.Slots
