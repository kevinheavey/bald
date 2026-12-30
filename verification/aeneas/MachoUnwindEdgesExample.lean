import MachoUnwindEdges
import RunForward

/-! Compact records of three functions, for which the assumptions of `edges_exact` hold. One of the functions has a personality function of its own file,
and one a personality function that others see. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_graph RunForward
open MachoUnwindEdgeCases MachoUnwindEdges
namespace MachoUnwindEdgesExample
attribute [local instance] MachoUnwindEdgeCases.types

theorem divide {a b : Nat} {ha hb} (h : b ≠ 0) : (num .U64 a ha / num .U64 b hb : Result Std.U64) = ok (num .U64 (a/b) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m, run, is⟩ := UScalar.div_spec (num .U64 a ha) (y := num .U64 b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is]; simp only [UScalar.ofNatCore_val_eq]))

theorem remainder {a b : Nat} {ha hb} (h : b ≠ 0) : (num .U64 a ha % num .U64 b hb : Result Std.U64) = ok (num .U64 (a%b) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)) := by
  obtain ⟨m, run, is⟩ := Straight.result (UScalar.rem_spec (num .U64 a ha) (y := num .U64 b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is]; simp only [UScalar.ofNatCore_val_eq]))

theorem times64 {a b : Nat} {ha hb} (h : a*b < 2^64) : UScalar.wrapping_mul (num .U64 a ha) (num .U64 b hb) = num .U64 (a*b) h := by
  obtain ⟨m, _, wrapped, is⟩ := Straight.times64 (num .U64 a ha) (num .U64 b hb) (by simp only [UScalar.ofNatCore_val_eq]; simp only [Std.U64.max_eq]; omega)
  exact wrapped.trans (UScalar.eq_of_val_eq (by rw [is]; simp only [UScalar.ofNatCore_val_eq]))
theorem times64' {a b : Nat} {ha hb} (h : a*b < 2^64) : Std.U64.wrapping_mul (num .U64 a ha) (num .U64 b hb) = num .U64 (a*b) h := times64 h
theorem halved {a : Nat} {ha} : (num .U32 a ha >>> 27#i32 : Result Std.U32) = ok (num .U32 (a / 2^27) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m, run, is, -⟩ := Straight.result (UScalar.ShiftRight_IScalar_spec (num .U32 a ha) 27#i32 (by decide) (by decide))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.shiftRight_eq_div_pow]; rfl))
theorem counted {n : Nat} (few : n ≤ 4294967295) : (n < 2^System.Platform.numBits) = True := eq_true (below_two few)

theorem ok_injective {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem run : ∃ row, add_compact_unwind_edges () 0#u32 rows = ok row := by
  refine ⟨?_, ?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [rows, object, records, vec, slice, part, symbol, calls, divide, remainder, times64, times64', counted, halved, bald_macho_types.N_EXT, bald_macho_types.N_SECT,
      bald_macho_types.N_TYPE, bald_macho_types.CPU_TYPE_ARM]
    rfl

theorem vec_is {α : Type} {l : List α} {h} : (vec l h).val = l := Slice.from_val _ _

/-- The order that Bald makes, for lists that are in order already. -/
theorem orders : Orders Unit := by
  intro relocs c r h1 h2
  change (if _ then _ else _) = _ at h1
  split at h1
  · next sorted =>
    obtain rfl := ok_injective h1
    obtain rfl := ok_injective h2
    exact ⟨sorted, fun _ => rfl⟩
  · simp at h1

theorem to_ {r : MachoUnwindEdgeCases.Info} {n : Nat} (h : symbolic r = false ∧ number r = n+1) : Leads object r n := by
  unfold Leads; rw [h.1]; exact h.2
theorem by_ {r : MachoUnwindEdgeCases.Info} {n : Nat} (y : bald_macho_types.Nlist64) (t : bald_macho_ids.InputSectionId) (s : symbolic r = true ∧ inside y = true ∧ UScalar.val t = n)
    (h1 : object.symbols.val[number r]? = some y) (h2 : object.sym_sect.val[number r]? = some t) : Leads object r n := by
  unfold Leads; rw [s.1]; exact ⟨y, t, h1, s.2.1, h2, s.2.2⟩

/-- **The function at 0 keeps its exception table and its personality function**, and the others their tables. Function 1 is behind a symbol. -/
theorem kept : ∃ row, add_compact_unwind_edges () 0#u32 rows = ok row ∧ More rows row ∧ Edge row 0#u32 0 2 ∧ Edge row 0#u32 0 3 ∧ Edge row 0#u32 1 2 ∧ Edge row 0#u32 5 2 := by
  obtain ⟨row, run⟩ := run
  obtain ⟨more, all⟩ := edges_exact (look := ()) (x := object) rfl (by decide) orders (compact := fun s => decide (s.flags = 1#u32)) (fun _ _ => rfl) run
  have one := all (part 1#u32 96#u64 records) (by rw [show object.sections.val = _ from vec_is]; simp) (by decide)
  have first := one 0 (by decide) ⟨0#i32, 1#u32⟩ 0 rfl (to_ (by decide))
  have second := one 1 (by decide) ⟨32#i32, 0x8000000#u32⟩ 1 rfl (by_ (symbol 15#u8) 1#u32 (by decide) rfl rfl)
  have third := one 2 (by decide) ⟨64#i32, 6#u32⟩ 5 rfl (to_ (by decide))
  exact ⟨row, run, more, first.1 ⟨24#i32, 3#u32⟩ 2 rfl (to_ (by decide)),
    first.2 ⟨16#i32, 0x8000002#u32⟩ 3 rfl (fun _ => ⟨symbol 14#u8, rfl, by decide⟩) (by_ (symbol 14#u8) 3#u32 (by decide) rfl rfl),
    second.1 ⟨56#i32, 3#u32⟩ 2 rfl (to_ (by decide)), third.1 ⟨88#i32, 3#u32⟩ 2 rfl (to_ (by decide))⟩

end MachoUnwindEdgesExample
#print axioms MachoUnwindEdgesExample.kept
