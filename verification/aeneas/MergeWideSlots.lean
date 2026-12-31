import MergeRadix

/-! A wide lookup table built from the finished starts. The last fragment to
reach a bucket boundary owns it. Gaps belong to the preceding fragment. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_merge_starts bald_merge_radix
variable {σ : Type} [Foreign σ]

theorem take_ends {α : Type} {s : Slice α} {n : Std.Usize} (room : n.val ≤ s.val.length) :
    Ends (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := n })
      fun t => t.val = s.val.take n.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact Ends.ret (by simp)
  · rename_i no
    exact absurd (by simpa [UScalar.le_equiv] using room) no

private theorem gap_ends {slots : Slice Std.U32} {next i stop : Std.Usize}
    (room : stop.val ≤ slots.val.length) (fits : i.val < 2^32) (prev : next.val < stop.val → 0 < i.val) :
    Ends (wide_loop0_loop0 slots next i stop) fun t =>
      t.val.length = slots.val.length ∧ ∀ b < stop.val,
        (b < next.val → t.val[b]? = slots.val[b]?) ∧
        (next.val ≤ b → ∃ w, t.val[b]? = some w ∧ w.val + 1 = i.val) := by
  unfold wide_loop0_loop0
  refine Ends.loops (fun x : Slice Std.U32 × Std.Usize => x.1.val.length = slots.val.length ∧ next.val ≤ x.2.val ∧
      ∀ b < x.2.val, (b < next.val → x.1.val[b]? = slots.val[b]?) ∧
        (next.val ≤ b → ∃ w, x.1.val[b]? = some w ∧ w.val + 1 = i.val))
    (fun x => stop.val - x.2.val) ?_ ⟨rfl,le_refl _,fun _ lt => ⟨fun _ => rfl,fun ge => absurd lt (Nat.not_lt.mpr ge)⟩⟩
  rintro ⟨xs,k⟩ ⟨size,le,prior⟩
  dsimp only at size le prior
  dsimp only [uncurry]
  unfold wide_loop0_loop0.body
  split
  · rename_i more
    rw [UScalar.lt_equiv] at more
    have pos := prev (by omega)
    have cast : (UScalar.cast .U32 i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt fits
    obtain ⟨w,run,wrap,diff⟩ := Straight.minus32 (UScalar.cast .U32 i) 1#u32 (by rw [cast]; exact pos)
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨j,run',wrap',sum⟩ := Straight.plusSize k 1#usize (by
      have h : stop.val ≤ Std.Usize.max := by scalar_tac
      omega)
    simp only [lift,bind_ok,run,wrap,run',wrap']
    refine (write_slice (by omega)).step fun ys put => Ends.ret ⟨⟨?_,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
    · dsimp only
      rw [(set_slice _ put).2,List.length_set,size]
    · dsimp only
      intro b lt
      rw [(set_slice _ put).2]
      rcases lt_or_eq_of_le (show b ≤ k.val by omega) with less | rfl
      · rw [List.getElem?_set_ne (by omega)]
        exact prior b less
      · rw [List.getElem?_set_self (by omega)]
        exact ⟨fun h => absurd h (Nat.not_lt.mpr le),fun _ => ⟨w,rfl,by rw [cast] at diff; change w.val = i.val - 1 at diff; omega⟩⟩
  · rename_i done_
    rw [UScalar.lt_equiv] at done_
    exact Ends.ret ⟨size,fun b lt => prior b (by omega)⟩

/-- For every boundary written so far, the fragment that starts at or
before it and whose successor (if present) starts after it. -/
def Owners (xs : List Std.U32) (off : Nat → Nat) (count through : Nat) : Prop :=
  ∀ b < through, ∃ w, xs[b]? = some w ∧ w.val < count ∧ off w.val ≤ b * 64 ∧
    (w.val + 1 < count → b * 64 < off (w.val + 1))

private theorem fill_ends {starts : Slice FragStart} {slots : Slice Std.U32} {off : Nat → Nat}
    (first : off 0 = 0) (small : starts.val.length < 2^32)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k)
    (room : ∀ k < starts.val.length, (off k + 63) / 64 < slots.val.length) :
    Ends (wide_loop0 starts slots 0#usize 0#usize) fun t =>
      t.val.length = slots.val.length ∧ Owners t.val off starts.val.length
        (if starts.val.length = 0 then 0 else (off (starts.val.length - 1) + 63) / 64 + 1) := by
  let upto (k : Nat) := if k = 0 then 0 else (off (k - 1) + 63) / 64 + 1
  unfold wide_loop0
  refine Ends.loops (fun x : Slice Std.U32 × Std.Usize × Std.Usize => x.1.val.length = slots.val.length ∧
      x.2.2.val ≤ starts.val.length ∧ x.2.1.val = upto x.2.2.val ∧ Owners x.1.val off x.2.2.val x.2.1.val)
    (fun x => starts.val.length - x.2.2.val) ?_ ⟨rfl,Nat.zero_le _,rfl,fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨xs,next,i⟩ ⟨size,le,at_,prior⟩
  dsimp only at size le at_ prior
  dsimp only [uncurry]
  unfold wide_loop0.body
  dsimp only
  split
  · rename_i more
    rw [UScalar.lt_equiv,Slice.len_val] at more
    change i.val < starts.val.length at more
    refine (read_slice (by exact more)).step fun s got => ?_
    obtain ⟨s',here,off_⟩ := each i.val more
    rw [at_slice s got] at here
    cases here
    have left : 1#u64 <<< FRAG_BUCKET_SHIFT = ok 64#u64 := by rw [shift_]; rfl
    have wrap : Std.U64.wrapping_shl 1#u64 FRAG_BUCKET_SHIFT = 64#u64 := by rw [shift_]; rfl
    obtain ⟨z,run,is⟩ := Straight.result (UScalar.div_ceil.spec (core.convert.num.FromU64U32.from s.in_off) 64#u64 (by decide))
    have value : z.val = (s.in_off.val + 63) / 64 := by rw [is,Nat.ceilDiv_eq_add_pred_div]; simp
    simp only [lift,bind_ok,left,wrap,core.num.U64.div_ceil,run]
    generalize cast_z : UScalar.cast .Usize z = bucket
    have bound : bucket.val = (off i.val + 63) / 64 := by
      rw [← off_,← value]
      rw [← cast_z]
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have fits : bucket.val < xs.val.length := by rw [bound,size]; exact room i.val more
    refine Ends.step (gap_ends (Nat.le_of_lt fits) (by omega) ?_) fun filled gap => ?_
    · intro before
      by_contra no
      have zero : i.val = 0 := by omega
      rw [zero,first] at bound
      omega
    refine (write_slice (by rw [gap.1]; exact fits)).step fun ys put => ?_
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    obtain ⟨j,run',wrap',sum⟩ := Straight.plusSize bucket 1#usize (by rw [← off_] at bound; have := s.in_off.hBounds; scalar_tac)
    obtain ⟨k,run2,wrap2,sum2⟩ := Straight.plusSize i 1#usize (by omega)
    simp only [run',wrap',run2,wrap2,bind_ok,lift]
    refine Ends.ret ⟨⟨?_,by dsimp only; omega,?_,?_⟩,by dsimp only; omega⟩
    · dsimp only
      rw [(set_slice _ put).2,List.length_set,gap.1,size]
    · dsimp only
      simp only [upto,sum,sum2,one,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false,bound]
    · dsimp only
      intro b lt
      rw [(set_slice _ put).2]
      rcases lt_or_eq_of_le (show b ≤ bucket.val by omega) with less | rfl
      · rw [List.getElem?_set_ne (by omega)]
        rcases lt_or_ge b next.val with early | after
        · rw [(gap.2 b less).1 early]
          obtain ⟨w,here,inside,below,above⟩ := prior b early
          refine ⟨w,here,by omega,below,fun _ => ?_⟩
          rcases lt_or_eq_of_le (show w.val + 1 ≤ i.val by omega) with earlier | last
          · exact above earlier
          · rw [last]; omega
        · obtain ⟨w,here,prev⟩ := (gap.2 b less).2 after
          refine ⟨w,here,by omega,?_,fun _ => by rw [prev]; omega⟩
          have pos : i.val ≠ 0 := by omega
          simp only [upto,pos,ite_false] at at_
          rw [show i.val - 1 = w.val by omega] at at_
          omega
      · have cast : (UScalar.cast .U32 i).val = i.val := by
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show i.val < 2^32; omega)
        rw [List.getElem?_set_self (by rw [gap.1]; exact fits)]
        exact ⟨_,rfl,by omega,by rw [cast]; omega,fun _ => by omega⟩
  · rename_i done_
    rw [UScalar.lt_equiv,Slice.len_val] at done_
    change ¬i.val < starts.val.length at done_
    have eq : i.val = starts.val.length := by omega
    rw [at_,eq] at prior
    exact Ends.ret ⟨size,prior⟩
/-- The extra slot is needed exactly when the last start rounds past the
final boundary. Only the slots through that boundary are handed on. -/
theorem wide_ends (storage : bald_input_storage.LinkStorage) (starts : Slice FragStart) (off : Nat → Nat)
    (first : off 0 = 0) (small : starts.val.length < 2^32) (grows : Grows off starts.val.length)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k) :
    Ends (bald_merge_starts.wide storage starts) fun t => ∃ slots, t = Slots.Wide slots ∧
      slots.val.length = (if starts.val.length = 0 then 0 else off (starts.val.length - 1) / 64 + 1) ∧
      Owners slots.val off starts.val.length slots.val.length := by
  unfold bald_merge_starts.wide
  simp only [core.slice.Slice.is_empty,bind_ok,decide_eq_true_eq]
  by_cases empty_ : starts.val.length = 0
  · have eq : starts.length = 0 := empty_
    simp only [eq,empty_,ite_true,bald_input_storage.LinkStorage.slice_zeroed,PreparedOffsetMap.wide,bind_ok]
    exact Ends.ret ⟨_,rfl,rfl,fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  have ne : starts.length ≠ 0 := empty_
  rw [ite_eq_right ne]
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have size : (Slice.len starts).val = starts.val.length := rfl
  obtain ⟨p,run,wrap,diff⟩ := Straight.minusSize (Slice.len starts) 1#usize (by omega)
  rw [size,one] at diff
  simp only [run,wrap,lift,bind_ok]
  refine (read_slice (by omega)).step fun last got => ?_
  have inside : p.val < starts.val.length := by omega
  obtain ⟨_,here,off_⟩ := each p.val inside
  rw [at_slice last got] at here
  cases here
  have shifted : last.in_off >>> FRAG_BUCKET_SHIFT = ok ⟨last.in_off.bv >>> 6⟩ ∧
      Std.U32.wrapping_shr last.in_off FRAG_BUCKET_SHIFT = ⟨last.in_off.bv >>> 6⟩ := by
    rw [shift_]; exact ⟨Straight.shrBy _ 6#u32 (by decide),rfl⟩
  have value : (UScalar.cast .Usize (⟨last.in_off.bv >>> 6⟩ : Std.U32)).val = last.in_off.val / 64 := by
    rw [small_size]
    show (last.in_off.bv >>> 6).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  simp only [shifted.1,shifted.2,lift,bind_ok]
  obtain ⟨len,run1,wrap1,sum1⟩ := Straight.plusSize (UScalar.cast .Usize (⟨last.in_off.bv >>> 6⟩ : Std.U32)) 1#usize
    (by rw [value]; scalar_tac)
  rw [value,off_,one] at sum1
  obtain ⟨room,run2,wrap2,sum2⟩ := Straight.plusSize len 1#usize (by rw [sum1,← off_]; scalar_tac)
  simp only [run1,wrap1,run2,wrap2,lift,bind_ok,bald_input_storage.LinkStorage.slice_zeroed]
  generalize zero : (Slice.from (List.replicate room.val (default : Std.U32)) _ : Slice Std.U32) = blank
  have blanks : blank.val.length = room.val := by rw [← zero]; simp
  refine Ends.step (fill_ends first small each ?_) fun filled ⟨length,valid⟩ => ?_
  · intro k lt
    have := grows.far (show k ≤ p.val by omega) inside
    omega
  refine Ends.step (take_ends (by omega)) fun xs taken => ?_
  have size_ : xs.val.length = len.val := by rw [taken,List.length_take]; omega
  simp only [PreparedOffsetMap.wide,bind_ok]
  refine Ends.ret ⟨xs,rfl,?_,?_⟩
  · rw [ite_eq_right empty_,size_,sum1,diff]
  · intro b lt
    rw [taken,List.getElem?_take,ite_eq_left (show b < len.val by omega)]
    rw [ite_eq_right empty_,← diff] at valid
    exact valid b (by omega)

#print axioms wide_ends
end bald_layout_bin_merge_dedup
