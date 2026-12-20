import RelrAuthSlots

/-! The production table writer converts both bounds and returns the
borrowed chunks through the range's backward function. This handles
every complete reservation, including the empty and padded cases. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth core.iter.traits.iterator

def payload (big : Bool) (ws : List Std.U64) := ws.flatMap (fun x => (wire big x).val)

theorem sequenceLength (ws : Slice Std.U64) (big : Bool) (i n : Nat) :
    (sequenceOf ws big i n).length = n := by
  induction n generalizing i <;> simp [sequenceOf, *]

theorem byteLength (xs : List Block) : (xs.flatMap (·.val)).length = xs.length * 8 := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem sequenceEq (ws : Slice Std.U64) (big : Bool) (i n : Nat)
    (len : i + n = ws.val.length) :
    (sequenceOf ws big i n).flatMap (·.val) = payload big (ws.val.drop i) := by
  induction n generalizing i with
  | zero => simp [sequenceOf, payload, show i = ws.val.length from len]
  | succ n ih =>
    have hi : i < ws.val.length := by omega
    rw [sequenceOf, List.flatMap_cons, ih _ (by omega), List.drop_eq_getElem_cons hi]
    simp only [payload, emit, List.flatMap_cons, List.getElem?_eq_getElem hi,
      core.option.Option.unwrap_or_some]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem tableSlots (s : Slice Std.U8) (pos size : Std.U64) (ws : Slice Std.U64)
    (big : Bool) (n : Nat) (amount : size.val = n * 8) (enough : ws.val.length ≤ n)
    (room : pos.val + size.val ≤ s.val.length) :
    write_table s pos size ws big ⦃ r t => r = .Ok () ∧
      t.val = s.val.setSlice! pos.val ((sequenceOf ws big 0 n).flatMap (·.val)) ⦄ := by
  have max := s.property
  have limit : Std.Usize.max ≤ Std.U64.max := by
    rcases Std.Usize.bounds_eq with h | h
    · rw [h]
      scalar_tac
    · exact h.le
  have cast : (UScalar.cast .U64 (Slice.len ws)).val = ws.val.length := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    · simp
    · simp
      scalar_tac
  unfold write_table
  apply WP.spec_bind (Std.U64.div_spec size (y := 8#u64) (by simp))
  intro slots h
  have count : slots.val = n := by simp [h, amount]
  have okSize : ¬UScalar.cast .U64 (Slice.len ws) > slots := by scalar_tac
  simp only [lift, bind_ok, okSize, ↓reduceIte]
  by_cases zero : n = 0
  case pos =>
    have eq : slots = 0#u64 := UScalar.eq_of_val_eq (by simp [count, zero])
    simp [eq, zero, sequenceOf, List.setSlice!]
  have positive : slots ≠ 0#u64 := by simp [count, zero]
  rw [ite_eq_right positive]
  have stored : Std.U64.wrapping_mul slots 8#u64 = size := by
    apply UScalar.eq_of_val_eq
    rw [Std.U64.wrapping_mul_val_eq, Nat.mod_eq_of_lt] <;> scalar_tac
  first
  | rw [stored]
  | apply WP.spec_bind (Std.U64.mul_spec (x := slots) (y := 8#u64) (by scalar_tac))
    intro x hx
    have : x = size := UScalar.eq_of_val_eq (by scalar_tac)
    subst x
  have check := Std.U64.checked_add_bv_spec pos size
  cases e : Std.U64.checked_add pos size with
  | none =>
    rw [e] at check
    change Std.U64.max < pos.val + size.val at check
    omega
  | some stop =>
    rw [e] at check
    have endEq : stop.val = pos.val + size.val := check.2.1
    simp only [FileOffset.checked_add, lift, e, bind_ok, core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch,
      bald_elf_relr.Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from]
    apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec pos)
    rintro _ ⟨good,_⟩
    obtain ⟨a,rfl,lo⟩ := good (by omega)
    simp only [bind_ok]
    apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec stop)
    rintro _ ⟨good',_⟩
    obtain ⟨b,rfl,hi⟩ := good' (by omega)
    simp only [bind_ok]
    apply WP.spec_bind (borrow s a b (by omega) (by omega))
    rintro ⟨o,back⟩ ⟨part,has,len,put⟩
    simp only at has len put
    subst o
    have width : part.val.length = n * 8 := by omega
    simp only [uncurry, core.option.Option.ok_or_else_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
      bind_ok]
    apply WP.spec_bind (core.slice.Slice.as_chunks_mut.spec 8#usize part (by simp))
    rintro ⟨⟨chunks,tail⟩,restore⟩ ⟨num,rem,_,_,_,replace⟩
    simp [width] at num rem replace
    simp only [uncurry, core.slice.Slice.iter_mut, Iterator.enumerate.trait_default_mut, bind_ok]
    apply WP.spec_bind (filled ws big chunks 0#usize id n (by simp [num]))
    rintro later ⟨_,rfl,ch⟩
    have list : later.iter.slice.val = sequenceOf ws big 0 n := by simpa using ch
    have len' : later.iter.slice.val.length = n := by rw [list, sequenceLength]
    have restored : (restore (later.iter.slice,tail)).val =
        (sequenceOf ws big 0 n).flatMap (·.val) := by
      rw [replace _ tail (len'.trans num.symm) rfl, list, rem, List.append_nil]
    have length : (restore (later.iter.slice,tail)).val.length = part.val.length := by
      rw [restored, width, byteLength, sequenceLength]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl,?_⟩
    rw [put _ length, restored, lo]

theorem table (s : Slice Std.U8) (pos size : Std.U64) (ws : Slice Std.U64)
    (big : Bool) (amount : size.val = ws.val.length * 8)
    (room : pos.val + size.val ≤ s.val.length) :
    write_table s pos size ws big ⦃ r t => r = .Ok () ∧
      t.val = s.val.setSlice! pos.val (payload big ws.val) ⦄ := by
  apply WP.spec_mono (tableSlots s pos size ws big _ amount (by exact le_rfl) room)
  rintro ⟨r,t⟩ ⟨rfl,h⟩
  simpa [sequenceEq ws big 0 _ (Nat.zero_add _)] using h

#print axioms tableSlots
#print axioms table
end Relr.Extracted.AuthSites
