import MergeRadix

/-! Direct lookup tables built from the finished starts. The last fragment to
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

variable {width : UScalarTy} {F : Type} {inst : core.ops.function.Fn F Std.Usize (UScalar width)} {index : F}

/-- The conversion into a slot keeps each fragment number. -/
private def SlotFits (inst : core.ops.function.Fn F Std.Usize (UScalar width)) (index : F) (n : Nat) : Prop :=
  ∀ i : Std.Usize, i.val < n → ∃ w, inst.call index i = ok w ∧ w.val = i.val

private theorem gap_ends {n : Nat} (exact_ : SlotFits inst index n) {slots : Slice (UScalar width)} {next i stop : Std.Usize}
    (room : stop.val ≤ slots.val.length) (fits : i.val < n) (prev : next.val < stop.val → 0 < i.val) :
    Ends (direct_loop0_loop0 inst slots index next i stop) fun t =>
      t.val.length = slots.val.length ∧ ∀ b < stop.val,
        (b < next.val → t.val[b]? = slots.val[b]?) ∧
        (next.val ≤ b → ∃ w, t.val[b]? = some w ∧ w.val + 1 = i.val) := by
  unfold direct_loop0_loop0
  refine Ends.loops (fun x : Slice (UScalar width) × Std.Usize => x.1.val.length = slots.val.length ∧ next.val ≤ x.2.val ∧
      ∀ b < x.2.val, (b < next.val → x.1.val[b]? = slots.val[b]?) ∧
        (next.val ≤ b → ∃ w, x.1.val[b]? = some w ∧ w.val + 1 = i.val))
    (fun x => stop.val - x.2.val) ?_ ⟨rfl,le_refl _,fun _ lt => ⟨fun _ => rfl,fun ge => absurd lt (Nat.not_lt.mpr ge)⟩⟩
  rintro ⟨xs,k⟩ ⟨size,le,prior⟩
  dsimp only at size le prior
  dsimp only [uncurry]
  unfold direct_loop0_loop0.body
  split
  · rename_i more
    rw [UScalar.lt_equiv] at more
    have pos := prev (by omega)
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨pred_,run,wrap,diff⟩ := Straight.minusSize i 1#usize pos
    obtain ⟨w,stored,cast⟩ := exact_ pred_ (by omega)
    obtain ⟨j,run',wrap',sum⟩ := Straight.plusSize k 1#usize (by
      have h : stop.val ≤ Std.Usize.max := by scalar_tac
      omega)
    simp only [lift,bind_ok,run,wrap,stored,run',wrap']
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
        exact ⟨fun h => absurd h (Nat.not_lt.mpr le),fun _ => ⟨w,rfl,by omega⟩⟩
  · rename_i done_
    rw [UScalar.lt_equiv] at done_
    exact Ends.ret ⟨size,fun b lt => prior b (by omega)⟩

/-- For every boundary written so far, the fragment that starts at or
before it and whose successor (if present) starts after it. -/
def Owners (xs : List (UScalar width)) (off : Nat → Nat) (count through : Nat) : Prop :=
  ∀ b < through, ∃ w, xs[b]? = some w ∧ w.val < count ∧ off w.val ≤ b * 64 ∧
    (w.val + 1 < count → b * 64 < off (w.val + 1))

/-- At each step the prefix through the end of the last fixed-width
fill has the right owners for the starts seen so far. The next fill
may cover some of the same slots. -/
private theorem fill_ends (copy : core.marker.Copy (UScalar width))
    (clones : ∀ w, copy.cloneInst.clone w = ok w) {starts : Slice FragStart} {slots : Slice (UScalar width)} {off : Nat → Nat}
    (exact_ : SlotFits inst index starts.val.length)
    (first : off 0 = 0) (small : starts.val.length < 2^32)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k)
    (room : ∀ k < starts.val.length, (off k + 63) / 64 + 8 ≤ slots.val.length) :
    Ends (direct_loop0 copy inst starts slots index 0#usize 0#usize) fun t =>
      t.val.length = slots.val.length ∧ Owners t.val off starts.val.length
        (if starts.val.length = 0 then 0 else (off (starts.val.length - 1) + 63) / 64 + 8) := by
  let upto (k : Nat) := if k = 0 then 0 else (off (k - 1) + 63) / 64 + 8
  unfold direct_loop0
  refine Ends.loops (fun x : Slice (UScalar width) × Std.Usize × Std.Usize => x.1.val.length = slots.val.length ∧
      x.2.2.val ≤ starts.val.length ∧ x.2.1.val = upto x.2.2.val ∧ Owners x.1.val off x.2.2.val x.2.1.val)
    (fun x => starts.val.length - x.2.2.val) ?_ ⟨rfl,Nat.zero_le _,rfl,fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨xs,next,i⟩ ⟨size,le,at_,prior⟩
  dsimp only at size le at_ prior
  dsimp only [uncurry]
  unfold direct_loop0.body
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
    have fits : bucket.val < xs.val.length := by rw [bound,size]; have := room i.val more; omega
    refine Ends.step (gap_ends exact_ (Nat.le_of_lt fits) more ?_) fun filled gap => ?_
    · intro before
      by_contra no
      have zero : i.val = 0 := by omega
      rw [zero,first] at bound
      omega
    obtain ⟨word,stored,cast⟩ := exact_ i more
    have eight : (8#usize : Std.Usize).val = 8 := rfl
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    obtain ⟨j,run',wrap',sum⟩ := Straight.plusSize bucket 8#usize (by rw [← off_] at bound; have := s.in_off.hBounds; scalar_tac)
    obtain ⟨k,run2,wrap2,sum2⟩ := Straight.plusSize i 1#usize (by omega)
    rw [eight] at sum
    have fits' : j.val ≤ filled.val.length := by
      have := room i.val more
      rw [gap.1,size]
      omega
    obtain ⟨⟨part,back⟩,cut,_,width',put⟩ :=
      Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        ⟨bucket,j⟩ filled (by change bucket.val ≤ j.val; omega) (by exact fits'))
    obtain ⟨over,fill,_,values⟩ := Straight.result (core.slice.Slice.fill.spec copy.cloneInst part word (by
      simp only [clones,WP.spec_ok]))
    have next_ : (back over).val = filled.val.setSlice! bucket.val (List.replicate 8 word) := by
      have length : part.length = j.val - bucket.val := width'
      rw [put,Slice.setSlice!_val,values,length,sum,Nat.add_sub_cancel_left]
    simp only [RUN,run',wrap',run2,wrap2,bind_ok,lift,core.slice.index.Slice.index_mut,cut,uncurry,stored,fill]
    refine Ends.ret ⟨⟨?_,by dsimp only; omega,?_,?_⟩,by dsimp only; omega⟩
    · dsimp only
      rw [next_,List.length_setSlice!,gap.1,size]
    · dsimp only
      simp only [upto,sum,sum2,one,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false,bound]
    · dsimp only
      intro b lt
      rw [next_]
      rcases lt_or_ge b bucket.val with less | after_
      · rw [List.setSlice!_getElem?_prefix _ _ _ _ less]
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
      · rw [List.setSlice!_getElem?_middle _ _ _ _ (by rw [List.length_replicate]; omega),
            List.getElem?_replicate,ite_eq_left (by omega)]
        exact ⟨_,rfl,by omega,by rw [cast]; omega,fun _ => by omega⟩
  · rename_i done_
    rw [UScalar.lt_equiv,Slice.len_val] at done_
    change ¬i.val < starts.val.length at done_
    have eq : i.val = starts.val.length := by omega
    rw [at_,eq] at prior
    exact Ends.ret ⟨size,prior⟩
private def Size (len : Std.Usize) (off : Nat → Nat) (count : Nat) : Prop :=
  len.val = (if count = 0 then 0 else off (count - 1) / 64 + 1) ∧ len.val + 8 ≤ Std.Usize.max ∧
  ∀ k < count, (off k + 63) / 64 ≤ len.val

private theorem len_ends {starts : Slice FragStart} {off : Nat → Nat} (grows : Grows off starts.val.length)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k) :
    Ends (direct_len starts) fun len => Size len off starts.val.length := by
  unfold direct_len
  simp only [core.slice.Slice.is_empty,bind_ok,decide_eq_true_eq]
  by_cases empty_ : starts.val.length = 0
  · have eq : starts.length = 0 := empty_
    simp only [eq,ite_true]
    exact Ends.ret ⟨by simp,by scalar_tac,fun _ lt => by omega⟩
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
  exact ⟨len,by first | exact run1 | exact congrArg ok wrap1,
    by rw [ite_eq_right empty_,sum1,diff],by rw [sum1,← off_]; scalar_tac,fun k lt => by
      have := grows.far (show k ≤ p.val by omega) inside
      omega⟩

/-- Even a last start rounding past the final boundary has room for a
whole fill. Only the slots through the final boundary are handed on. -/
private theorem direct_ends (copy : core.marker.Copy (UScalar width))
    (clones : ∀ w, copy.cloneInst.clone w = ok w) {starts : Slice FragStart} {off : Nat → Nat} {len : Std.Usize}
    (first : off 0 = 0) (small : starts.val.length < 2^32)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k)
    (size : Size len off starts.val.length) (exact_ : SlotFits inst index starts.val.length)
    (slots : Slice (UScalar width)) (room : slots.val.length = len.val + 8) :
    Ends (direct copy inst starts slots index) fun filled =>
      filled.val.length = len.val + 8 ∧ Owners filled.val off starts.val.length len.val := by
  obtain ⟨count,_,fits⟩ := size
  obtain ⟨filled,ran,length,valid⟩ := fill_ends (slots := slots) copy clones exact_ first small each
    (fun k lt => by have := fits k lt; omega)
  refine ⟨filled,ran,length.trans room,fun b lt => valid b ?_⟩
  split at count <;> simp only [*,ite_true,ite_false] <;> omega

private theorem restrict_owners {xs ys : Slice (UScalar width)} {off : Nat → Nat} {count len : Nat}
    (owners : Owners xs.val off count len) (taken : ys.val = xs.val.take len) :
    Owners ys.val off count ys.val.length := by
  intro b lt
  rw [taken,List.length_take] at lt
  rw [taken,List.getElem?_take,ite_eq_left (show b < len by omega)]
  exact owners b (by omega)

theorem wide_ends (storage : bald_input_storage.LinkStorage) (starts : Slice FragStart) (off : Nat → Nat)
    (first : off 0 = 0) (small : starts.val.length < 2^32) (grows : Grows off starts.val.length)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k) :
    Ends (bald_merge_starts.wide storage starts) fun t => ∃ slots, t = Slots.Wide slots ∧
      slots.val.length = (if starts.val.length = 0 then 0 else off (starts.val.length - 1) / 64 + 1) ∧
      Owners slots.val off starts.val.length slots.val.length := by
  unfold bald_merge_starts.wide
  refine Ends.step (len_ends grows each) fun len size => ?_
  obtain ⟨n,run,wrap,sum⟩ := Straight.plusSize len 8#usize size.2.1
  have one : (1#usize : Std.Usize).val = 1 := rfl
  simp only [RUN,run,wrap,lift,bind_ok,bald_input_storage.LinkStorage.slice_zeroed]
  have fits : SlotFits wide.closure.Insts.CoreOpsFunctionFnTupleUsizeU32 () starts.val.length := by
    intro i lt
    refine ⟨UScalar.cast .U32 i,rfl,?_⟩
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show i.val < 2^32; omega)
  refine Ends.step (direct_ends core.marker.CopyU32 (fun _ => rfl) first small each size fits _ (by simp [sum])) fun filled ⟨length,valid⟩ => ?_
  refine Ends.step (take_ends (by omega)) fun xs taken => ?_
  simp only [PreparedOffsetMap.wide,bind_ok]
  exact Ends.ret ⟨xs,rfl,by rw [taken,List.length_take,length,Nat.min_eq_left (by omega),size.1],
    restrict_owners valid taken⟩

/-- A direct compact index uses absolute u16 fragment numbers with zero
bases. The end marker never needs a slot, so exactly 65,536 starts fit. -/
theorem narrow_ends (storage : bald_input_storage.LinkStorage) (starts : Slice FragStart) (off : Nat → Nat)
    (first : off 0 = 0) (small : starts.val.length ≤ 65536) (grows : Grows off starts.val.length)
    (each : ∀ k < starts.val.length, ∃ s, starts.val[k]? = some s ∧ s.in_off.val = off k) :
    Ends (bald_merge_starts.narrow storage starts) fun t => Prepared t ∧ ∃ fine bases, t = Slots.Compact fine bases ∧
      (∀ c ∈ bases.val, c.val = 0) ∧ fine.val.length = (if starts.val.length = 0 then 0 else off (starts.val.length - 1) / 64 + 1) ∧
      Owners fine.val off starts.val.length fine.val.length := by
  unfold bald_merge_starts.narrow
  refine Ends.step (len_ends grows each) fun len size => ?_
  obtain ⟨n,run,wrap,sum⟩ := Straight.plusSize len 8#usize size.2.1
  have one : (1#usize : Std.Usize).val = 1 := rfl
  simp only [RUN,run,wrap,lift,bind_ok,bald_input_storage.LinkStorage.slice_zeroed]
  have fits : SlotFits narrow.closure.Insts.CoreOpsFunctionFnTupleUsizeU16 () starts.val.length := by
    intro i lt
    refine ⟨UScalar.cast .U16 i,rfl,?_⟩
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show i.val < 2^16; omega)
  refine Ends.step (direct_ends core.marker.CopyU16 (fun _ => rfl) first (by omega) each size fits _ (by simp [sum])) fun filled ⟨length,valid⟩ => ?_
  obtain ⟨nb,nb_,how⟩ := Straight.result (UScalar.div_ceil.spec len 256#usize (by decide))
  have bases_len : nb.val = (len.val + 255) / 256 := by rw [how,Nat.ceilDiv_eq_add_pred_div]; simp
  simp only [blocks,core.num.Usize.div_ceil,nb_,bind_ok,bald_input_storage.LinkStorage.slice_zeroed]
  refine Ends.step (take_ends (by omega)) fun xs taken => ?_
  have size_ : xs.val.length = len.val := by rw [taken,List.length_take]; omega
  have at_len : Slice.len xs = len := UScalar.eq_of_val_eq size_
  generalize zero : (Slice.from (List.replicate nb.val (default : Std.U32)) _ : Slice Std.U32) = bases
  have zeros : ∀ c ∈ bases.val, c.val = 0 := by
    intro c mem
    rw [← zero] at mem
    simp only [Slice.from_val] at mem
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    rfl
  have total : Slice.len bases = nb := by apply UScalar.eq_of_val_eq; rw [Slice.len_val,← zero]; simp
  simp only [PreparedOffsetMap.compact,at_len,blocks,core.num.Usize.div_ceil,nb_,bind_ok,total,
    Straight.holds True trivial]
  refine Ends.ret ⟨?_,xs,bases,rfl,zeros,size_.trans size.1,restrict_owners valid taken⟩
  constructor
  · rw [size_,← bases_len,← zero]; simp
  · intro i c f mem _
    rw [zeros c (List.mem_of_getElem? mem)]
    scalar_tac

#print axioms wide_ends
#print axioms narrow_ends
end bald_layout_bin_merge_dedup
