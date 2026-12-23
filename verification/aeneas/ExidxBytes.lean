import LeFields
import ExidxRows

/-! The words of ARM's exception index, in either byte order, and where they go in a table that other data can share. -/
open Aeneas Aeneas.Std Result bald_arm_exidx
set_option linter.unusedSimpArgs false
namespace ExidxBytes
open ExidxRows (Row)

/-- The distance from `p` to `t` in the 32-bit address space, as a signed number. -/
def distance (t p : Nat) : Int := ((t : Int) - p).bmod (2 ^ 32)

/-- A PREL31 field at `p` can name `t`. -/
def Near (t p : Nat) : Prop := -2 ^ 30 ≤ distance t p ∧ distance t p < 2 ^ 30
instance (t p : Nat) : Decidable (Near t p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The address that a PREL31 field at `p` names: its bit 30 is the sign. -/
def names (p w : Nat) : Nat := (p + w + if 2 ^ 30 ≤ w then 2 ^ 31 else 0) % 2 ^ 32

/-- The row says that nothing unwinds and its code is below everything that a field at `p` can name. -/
def Below (r : Row) (p : Nat) : Prop := r.2.1.val = 1 ∧ distance r.1.val p < -2 ^ 30

/-- The words at `p` say what the row does. The code of a CANTUNWIND that is too far below starts at the lowest address in reach. -/
def Says (p w0 w1 : Nat) (r : Row) : Prop :=
  w0 < 2 ^ 31 ∧ (names p w0 = r.1.val % 2 ^ 32 ∨ Below r p ∧ (names p w0 + 2 ^ 30) % 2 ^ 32 = p % 2 ^ 32) ∧
    match r.2.2 with
    | none => w1 = r.2.1.val
    | some x => w1 < 2 ^ 31 ∧ names (p + 4) w1 = x.val % 2 ^ 32

def Reaches (p : Nat) (r : Row) : Prop := (Near r.1.val p ∨ Below r p) ∧ ∀ x ∈ r.2.2, Near x.val (p + 4)

private theorem narrow (t p : Std.U64) : (UScalar.hcast .I32 (core.num.U64.wrapping_sub t p) : Std.I32).val = distance t.val p.val := by
  change ((t.bv - p.bv).setWidth 32).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod,BitVec.toNat_setWidth,BitVec.toNat_sub]
  have a : t.bv.toNat = t.val := rfl
  have b : p.bv.toNat = p.val := rfl
  have c : t.val < 2 ^ 64 := t.bv.isLt
  have d : p.val < 2 ^ 64 := p.bv.isLt
  rw [a,b,distance,Int.bmod_def,Int.bmod_def]
  push_cast
  split <;> split <;> omega

private theorem reach_exact (t p : Std.U64) : bald_arm_exidx_elide.reach.in_prel31 t p = ok (decide (Near t.val p.val)) := by
  have wide : (core.convert.num.FromI64I32.from (UScalar.hcast .I32 (core.num.U64.wrapping_sub t p))).val = distance t.val p.val := by
    rw [core.convert.num.FromI64I32.from_val_eq,narrow]
  unfold bald_arm_exidx_elide.reach.in_prel31
  simp only [lift,bind_ok]
  generalize core.convert.num.FromI64I32.from (UScalar.hcast .I32 (core.num.U64.wrapping_sub t p)) = v at wide
  have le : core.cmp.impls.PartialOrdI64.le (-1073741824)#i64 v = decide ((-1073741824 : Int) ≤ v.val) := rfl
  have lt : core.cmp.impls.PartialOrdI64.lt v 1073741824#i64 = decide (v.val < 1073741824) := rfl
  have near : Near t.val p.val ↔ (-1073741824 : Int) ≤ v.val ∧ v.val < 1073741824 := by rw [wide]; rfl
  by_cases h : (-1073741824 : Int) ≤ v.val <;> simp [core.ops.range.Range.contains,le,lt,h,near]

private theorem low_exact (t p : Std.U64) (near : Near t.val p.val) (w : Std.U32)
    (is : w = (UScalar.cast .U32 (core.num.U64.wrapping_sub t p) : Std.U32) &&& 2147483647#u32) :
    w.val < 2 ^ 31 ∧ names p.val w.val = t.val % 2 ^ 32 := by
  have c : t.val < 2 ^ 64 := t.bv.isLt
  have d : p.val < 2 ^ 64 := p.bv.isLt
  have val : w.val = ((2 ^ 64 - p.val + t.val) % 2 ^ 64) % 2 ^ 32 % 2 ^ 31 := by
    rw [is,UScalar.val_and]
    change (UScalar.cast .U32 (core.num.U64.wrapping_sub t p) : Std.U32).val &&& (2 ^ 31 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,UScalar.cast_val_eq]
    change (t.bv - p.bv).toNat % 2 ^ 32 % 2 ^ 31 = _
    rw [BitVec.toNat_sub]
    rfl
  obtain ⟨lo,hi⟩ := near
  unfold distance at lo hi
  rw [Int.bmod_def] at lo hi
  unfold names
  split at lo <;> split at hi <;> split <;> omega

theorem encode_exact (r : Row) (p : Std.U64) (room : p.val + 4 < 2 ^ 64) : ∃ o, rows.encode r p = ok o ∧
    match o with
    | some (f,w0,w1) => Reaches p.val r ∧ Says p.val w0.val w1.val r ∧ (f = r.1 ∨ Below r p.val)
    | none => ¬ Reaches p.val r := by
  obtain ⟨function,unwind,extab⟩ := r
  have one : bald_elf_arm.EXIDX_CANTUNWIND = 1#u32 := by simp [bald_elf_arm.EXIDX_CANTUNWIND]
  have word : unwind = 1#u32 ↔ unwind.val = 1 := UScalar.eq_equiv _ _
  obtain ⟨q,add,wadd,isq⟩ := Straight.plus64 p 4#u64 (by change _ + 4 ≤ _; scalar_tac)
  have isq : q.val = p.val + 4 := isq
  -- The address that the first word names.
  obtain ⟨f,run,near,same⟩ : ∃ f, (if unwind = bald_elf_arm.EXIDX_CANTUNWIND then bald_elf_arm.encode.in_reach function p else ok function) = ok f ∧
      (Near f.val p.val ↔ Near function.val p.val ∨ Below (function,unwind,extab) p.val) ∧
      (f = function ∨ Below (function,unwind,extab) p.val ∧ (f.val + 2 ^ 30) % 2 ^ 32 = p.val % 2 ^ 32) := by
    rw [one]
    by_cases cant : unwind.val = 1
    swap
    · refine ⟨function,ite_eq_right (fun h => cant (word.mp h)),?_,.inl rfl⟩
      simp [Below,cant]
    rw [ite_eq_left (word.mpr cant)]
    unfold bald_elf_arm.encode.in_reach
    simp only [lift,bind_ok]
    have small : ((UScalar.hcast .I32 (core.num.U64.wrapping_sub function p) : Std.I32) < (-1073741824)#i32) ↔ distance function.val p.val < -2 ^ 30 := by
      rw [IScalar.lt_equiv,narrow]; rfl
    by_cases low : distance function.val p.val < -2 ^ 30
    · rw [ite_eq_left (small.mpr low)]
      have val : (UScalar.cast .U64 (core.num.U32.wrapping_sub (UScalar.cast .U32 p) 1073741824#u32) : Std.U64).val = (2 ^ 32 - 2 ^ 30 + p.val % 2 ^ 32) % 2 ^ 32 := by
        rw [UScalar.cast_val_eq]
        have : (core.num.U32.wrapping_sub (UScalar.cast .U32 p) 1073741824#u32).val = (2 ^ 32 - 2 ^ 30 + p.val % 2 ^ 32) % 2 ^ 32 := by
          refine (BitVec.toNat_sub (n := 32) (UScalar.cast .U32 p : Std.U32).bv 1073741824#32).trans ?_
          have : (UScalar.cast .U32 p : Std.U32).bv.toNat = p.val % 2 ^ 32 := UScalar.cast_val_eq ..
          rw [this]; rfl
        rw [this]
        exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (2 ^ 32 - 2 ^ 30 + p.val % 2 ^ 32) (show 0 < 2 ^ 32 by decide); exact Nat.lt_trans this (by decide))
      have below : Below (function,unwind,extab) p.val := ⟨cant,low⟩
      refine ⟨_,rfl,iff_of_true ?_ (.inr below),.inr ⟨below,?_⟩⟩
      · unfold Near distance
        rw [val,Int.bmod_def]
        push_cast
        split <;> omega
      · rw [val]; omega
    · rw [ite_eq_right (fun h => low (small.mp h))]
      exact ⟨function,rfl,⟨.inl,fun h => h.resolve_right (fun b => low b.2)⟩,.inl rfl⟩
  unfold rows.encode
  simp only [uncurry,run,bind_ok,reach_exact]
  by_cases there : Near f.val p.val
  swap
  · refine ⟨none,by simp only [there,decide_false,Bool.false_eq_true,ite_false],fun h => there (near.mpr h.1)⟩
  simp only [there,decide_true,ite_true,lift,bind_ok]
  obtain ⟨b0,n0⟩ := low_exact f p there _ rfl
  generalize (UScalar.cast .U32 (core.num.U64.wrapping_sub f p) : Std.U32) &&& 2147483647#u32 = w0 at b0 n0
  have first : names p.val w0.val = function.val % 2 ^ 32 ∨ Below (function,unwind,extab) p.val ∧ (names p.val w0.val + 2 ^ 30) % 2 ^ 32 = p.val % 2 ^ 32 := by
    rcases same with rfl | ⟨low,is⟩
    · exact .inl n0
    · exact .inr ⟨low,by rw [n0]; omega⟩
  cases extab with
  | none => exact ⟨_,rfl,⟨near.mp there,by simp⟩,⟨b0,first,rfl⟩,same.imp_right And.left⟩
  | some x =>
    simp only [add,wadd,bind_ok]
    by_cases far : Near x.val q.val
    swap
    · refine ⟨none,by simp only [far,decide_false,Bool.false_eq_true,ite_false],fun h => far ?_⟩
      rw [isq]; exact h.2 x (by simp)
    simp only [far,decide_true,ite_true]
    obtain ⟨b1,n1⟩ := low_exact x q far _ rfl
    rw [isq] at n1 far
    exact ⟨_,rfl,⟨near.mp there,fun y h => by obtain rfl : x = y := by simpa using h
                                              exact far⟩,⟨b0,first,b1,n1⟩,same.imp_right And.left⟩

/-- The word at byte `k` in the target's order. -/
def word (big : Bool) (l : List Std.U8) (k : Nat) : Nat :=
  if big then Stub.unsigned (Stub.field l k 4).reverse else Stub.unsigned (Stub.field l k 4)

private theorem ordered (big : Bool) (v : Std.U32) : ∃ a : Array Std.U8 4#usize,
    rows.store.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call big v = ok a ∧
      (if big then Stub.unsigned a.val.reverse else Stub.unsigned a.val) = v.val := by
  unfold rows.store.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call
  cases big
  · exact ⟨_,rfl,LeFields.value32 v⟩
  · refine ⟨_,rfl,?_⟩
    have : (core.num.U32.to_be_bytes v).val = (core.num.U32.to_le_bytes v).val.reverse := by
      simp [core.num.U32.to_be_bytes,core.num.U32.to_le_bytes,BitVec.toBEBytes]
    simp only [ite_true,this,List.reverse_reverse]
    exact LeFields.value32 v

private theorem copies (dst src : Slice Std.U8) (h : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok src := by
  obtain ⟨c,run,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dst src h)
  rw [run,same]

private theorem store_exact (slot : Slice Std.U8) (w0 w1 : Std.U32) (big : Bool) (size : slot.val.length = 8) :
    ∃ out, rows.store slot w0 w1 big = ok out ∧ out.val.length = 8 ∧ word big out.val 0 = w0.val ∧ word big out.val 4 = w1.val := by
  obtain ⟨a0,run0,val0⟩ := ordered big w0
  obtain ⟨a1,run1,val1⟩ := ordered big w1
  have l0 : a0.val.length = 4 := by simp
  have l1 : a1.val.length = 4 := by simp
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have cut : (4#usize : Std.Usize) ≤ slot.length := by change (4#usize : Std.Usize).val ≤ slot.val.length; omega
  have parts : ∃ x y back, core.slice.Slice.split_at_mut slot 4#usize = ok ((x,y),back) ∧ x.val.length = 4 ∧ y.val.length = 4 ∧
      ∀ u v : Slice Std.U8, u.val.length = 4 → v.val.length = 4 → (back (u,v)).val = u.val ++ v.val := by
    refine ⟨_,_,_,by unfold core.slice.Slice.split_at_mut; exact dite_eq_left cut,by simp [size],by simp [size],?_⟩
    intro u v hu hv
    have both : u.length = (slot.val.splitAt (4#usize : Std.Usize).val).fst.length ∧ v.length = (slot.val.splitAt (4#usize : Std.Usize).val).snd.length := by
      simp [hu,hv,size]
    simp only [both,and_self,↓reduceDIte,Slice.from_val]
  obtain ⟨x,y,back,split_,lx,ly,join⟩ := parts
  have s0 : (Array.to_slice a0).val = a0.val := by simp [Array.to_slice]
  have s1 : (Array.to_slice a1).val = a1.val := by simp [Array.to_slice]
  have joined := join (Array.to_slice a0) (Array.to_slice a1) (by rw [s0,l0]) (by rw [s1,l1])
  rw [s0,s1] at joined
  refine ⟨back (Array.to_slice a0,Array.to_slice a1),?_,by rw [joined]; simp,?_,?_⟩
  · unfold rows.store
    simp only [split_,bind_ok,uncurry,run0,run1,lift,copies x _ (by rw [s0,l0,lx]),copies y _ (by rw [s1,l1,ly])]
  · rw [word,joined,Stub.field,List.drop_zero,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
    exact val0
  · rw [word,joined,Stub.field,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,List.take_of_length_le (by omega)]
    exact val1

private theorem word_same (big : Bool) (l l' : List Std.U8) (k k' : Nat) (h : ∀ m < 4, l[k + m]? = l'[k' + m]?) : word big l k = word big l' k' := by
  have : Stub.field l k 4 = Stub.field l' k' 4 := by
    apply List.ext_getElem?
    intro m
    by_cases small : m < 4
    · simpa [Stub.field,List.getElem?_take,small] using h m small
    · simp [Stub.field,List.getElem?_take,small]
  rw [word,this]; rfl

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]
  simp only [bind_ok]

private theorem reads {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,List.getElem?_eq_getElem h]

private theorem pushes {α : Type} (v : alloc.vec.Vec α) (r : α) (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v r = ok w ∧ w.val = v.val ++ [r] :=
  Straight.result (alloc.vec.Vec.push_spec v r room)

/-- The offsets of the 8-byte slots that one range has room for. -/
def steps (r : Std.U64 × Std.U64) : List Nat := (List.range (r.2.val / 8)).map (r.1.val + 8 * ·)

private theorem steps_exact (begin_ : Std.U64) (hi : Std.Usize) (room : begin_.val + 8 * hi.val ≤ Std.Usize.max) :
    ∀ (n : Nat) (i : Std.Usize) (offsets : alloc.vec.Vec Std.Usize), i.val + n = hi.val → offsets.val.length + n ≤ Std.Usize.max →
    ∃ v, rows.slots_loop0_loop0 ⟨i,hi⟩ offsets begin_ = ok v ∧
      v.val.map (·.val) = offsets.val.map (·.val) ++ (List.range' i.val n).map (begin_.val + 8 * ·) := by
  intro n
  induction n with
  | zero =>
    intro i offsets at_ few
    refine ⟨offsets,?_,by simp⟩
    rw [rows.slots_loop0_loop0,loop.eq_def]
    simp [rows.slots_loop0_loop0.body,stop i hi (by omega)]
  | succ n ih =>
    intro i offsets at_ few
    obtain ⟨j,isj,next⟩ := advance i hi (by omega)
    have eight : (8#usize : Std.Usize).val = 8 := by simp
    have small : (UScalar.cast .Usize begin_ : Std.Usize).val = begin_.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := Std.Usize.max; scalar_tac)
    obtain ⟨a,mul,wmul,isa⟩ := Straight.timesSize i 8#usize (by rw [eight]; omega)
    rw [eight] at isa
    obtain ⟨b,add,wadd,isb⟩ := Straight.plusSize (UScalar.cast .Usize begin_) a (by omega)
    obtain ⟨w,push,isw⟩ := pushes offsets b (by omega)
    obtain ⟨v,run,isv⟩ := ih j w (by omega) (by rw [isw]; simp; omega)
    refine ⟨v,?_,?_⟩
    · rw [rows.slots_loop0_loop0,again (y := (⟨j,hi⟩,w)) (by
        simp only [rows.slots_loop0_loop0.body,next,bind_ok,uncurry,lift,mul,wmul,add,wadd,push])]
      exact run
    · rw [isv,isw,isj,List.range'_succ]
      simp [isb,small,isa,Nat.mul_comm]

/-- The slots are the 8-byte steps of each range, in order. -/
theorem slots_exact (ranges : Slice (Std.U64 × Std.U64)) (inside : ∀ r ∈ ranges.val, r.1.val + r.2.val ≤ Std.Usize.max)
    (few : (ranges.val.flatMap steps).length ≤ Std.Usize.max) :
    ∃ v, rows.slots ranges = ok v ∧ v.val.map (·.val) = ranges.val.flatMap steps := by
  have go : ∀ (n i : Nat) (offsets : alloc.vec.Vec Std.Usize), i + n = ranges.val.length →
      offsets.val.length + ((ranges.val.drop i).flatMap steps).length ≤ Std.Usize.max →
      ∃ v, rows.slots_loop0 ⟨ranges,i⟩ offsets = ok v ∧ v.val.map (·.val) = offsets.val.map (·.val) ++ (ranges.val.drop i).flatMap steps := by
    intro n
    induction n with
    | zero =>
      intro i offsets at_ _
      refine ⟨offsets,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
      rw [rows.slots_loop0,loop.eq_def]
      have : ¬ i < ranges.val.length := by omega
      simp [rows.slots_loop0.body,core.slice.iter.IteratorSliceIter.next,this]
    | succ n ih =>
      intro i offsets at_ few
      have lt : i < ranges.val.length := by omega
      have next : core.slice.iter.IteratorSliceIter.next ⟨ranges,i⟩ = ok (some ranges.val[i],⟨ranges,i+1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,lt]
        rfl
      have fits := inside _ (List.getElem_mem lt)
      rw [List.drop_eq_getElem_cons lt] at few ⊢
      generalize ranges.val[i] = r at next fits few
      obtain ⟨begin_,size⟩ := r
      have fits : begin_.val + size.val ≤ Std.Usize.max := fits
      have cast : (UScalar.cast .Usize size : Std.Usize).val = size.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨count,div,isc⟩ := UScalar.div_spec (UScalar.cast .Usize size : Std.Usize) (y := 8#usize) (by simp)
      have eight : (8#usize : Std.Usize).val = 8 := by simp
      have isc : count.val = size.val / 8 := by simpa [cast,eight] using isc
      have len : (steps (begin_,size)).length = size.val / 8 := by simp [steps]
      rw [List.flatMap_cons,List.length_append,len] at few
      obtain ⟨w,run,isw⟩ := steps_exact begin_ count (by omega) count.val 0#usize offsets (by simp) (by omega)
      have lw : w.val.length = offsets.val.length + size.val / 8 := by
        have := congrArg List.length isw
        simpa [isc] using this
      obtain ⟨v,rest,isv⟩ := ih (i + 1) w (by omega) (by omega)
      refine ⟨v,?_,?_⟩
      · rw [rows.slots_loop0,again (y := (⟨ranges,i + 1⟩,w)) (by simp only [rows.slots_loop0.body,next,bind_ok,uncurry,lift,div,run])]
        exact rest
      · rw [isv,isw,List.flatMap_cons,isc]
        simp [steps,List.range_eq_range']
  obtain ⟨v,run,is⟩ := go ranges.val.length 0 (alloc.vec.Vec.new Std.Usize) (by omega) (by change 0 + _ ≤ _; rw [Nat.zero_add]; exact few)
  exact ⟨v,by simpa [rows.slots,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using run,by simpa using is⟩

/-- What the caller learns about a row: the code it now names, its address, its unwind word and its exception table. -/
abbrev Written := Std.U64 × Std.U64 × Std.U32 × Option Std.U64

/-- Every row's words are in its own slot, in the target's order, and nothing else changes. Any error names the first row that is out of reach. -/
def Filled (addr : Nat) (slots : List Std.Usize) (rows : List Row) (big : Bool) (t : List Std.U8) (old : List Written) (i : Nat)
    (res : core.result.Result (alloc.vec.Vec Written) Std.U64) (out : List Std.U8) : Prop :=
  out.length = t.length ∧
  (∀ k, (∀ j o, i ≤ j → j < rows.length → slots[j]? = some o → k < o.val ∨ o.val + 8 ≤ k) → out[k]? = t[k]?) ∧
  match res with
  | .Ok w => ∃ more, w.val = old ++ more ∧ more.length = rows.length - i ∧
      ∀ j o r, i ≤ j → slots[j]? = some o → rows[j]? = some r →
        Reaches (addr + o.val) r ∧ Says (addr + o.val) (word big out o.val) (word big out (o.val + 4)) r ∧
        ∃ f p, more[j - i]? = some (f,p,r.2) ∧ p.val = addr + o.val ∧ (f = r.1 ∨ Below r (addr + o.val))
  | .Err p => ∃ j o r, i ≤ j ∧ slots[j]? = some o ∧ rows[j]? = some r ∧ p.val = addr + o.val ∧ ¬ Reaches p.val r ∧
      ∀ j' o' r', i ≤ j' → j' < j → slots[j']? = some o' → rows[j']? = some r' → Reaches (addr + o'.val) r'

private theorem fill_from (addr : Std.U64) (slots : Slice Std.Usize) (rs : Slice Row) (big : Bool) (hi : Std.Usize) (all : hi.val = rs.val.length)
    (enough : rs.val.length ≤ slots.val.length) (size : Nat) (inside : ∀ o ∈ slots.val, o.val + 8 ≤ size)
    (apart : ∀ (i j : Nat) (a b : Std.Usize), i < j → slots.val[i]? = some a → slots.val[j]? = some b → a.val + 8 ≤ b.val ∨ b.val + 8 ≤ a.val)
    (room : addr.val + size + 4 ≤ 2 ^ 64) :
    ∀ (n : Nat) (i : Std.Usize) (table : Slice Std.U8) (old : alloc.vec.Vec Written), i.val + n = hi.val → table.val.length = size →
      old.val.length = i.val → ∃ res out, rows.fill_loop ⟨i,hi⟩ table addr slots rs big old = ok (res,out) ∧
        Filled addr.val slots.val rs.val big table.val old.val i.val res out.val := by
  intro n
  induction n with
  | zero =>
    intro i table old at_ _ _
    refine ⟨.Ok old,table,?_,rfl,fun _ _ => rfl,[],by simp,by simp; omega,?_⟩
    · rw [rows.fill_loop,loop.eq_def]
      simp [rows.fill_loop.body,stop i hi (by omega)]
    · intro j o r le _ is
      have := (List.getElem?_eq_some_iff.mp is).1
      omega
  | succ n ih =>
    intro i table old at_ len held
    obtain ⟨j,isj,next⟩ := advance i hi (by omega)
    have lr : i.val < rs.val.length := by omega
    have ls : i.val < slots.val.length := by omega
    have get_slot := reads slots i ls
    have get_row := reads rs i lr
    have mem := inside _ (List.getElem_mem ls)
    have is_slot := List.getElem?_eq_getElem ls
    have is_row := List.getElem?_eq_getElem lr
    generalize slots.val[i.val] = o at get_slot mem is_slot
    generalize rs.val[i.val] = r at get_row is_row
    have cast : (UScalar.cast .U64 o : Std.U64).val = o.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change o.val < 2 ^ 64; omega)
    obtain ⟨p,add,wadd,isp⟩ := Straight.plus64 addr (UScalar.cast .U64 o) (by rw [cast]; scalar_tac)
    rw [cast] at isp
    obtain ⟨e,enc,means⟩ := encode_exact r p (by omega)
    cases e with
    | none =>
      refine ⟨.Err p,table,?_,rfl,fun _ _ => rfl,i.val,o,r,Nat.le_refl _,is_slot,is_row,isp,means,by intros; omega⟩
      rw [rows.fill_loop,loop.eq_def]
      simp only [rows.fill_loop.body,next,bind_ok,uncurry,get_slot,get_row,lift,add,wadd,enc]
    | some t =>
      obtain ⟨f,w0,w1⟩ := t
      obtain ⟨reach,said,named⟩ := means
      have top : table.val.length ≤ Std.Usize.max := table.property
      have eight : (8#usize : Std.Usize).val = 8 := by simp
      obtain ⟨m,plus,wplus,ism⟩ := Straight.plusSize o 8#usize (by omega)
      rw [eight] at ism
      obtain ⟨⟨a,back⟩,cut,_,la,put⟩ := Straight.result
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨o,m⟩ table
          (by change o.val ≤ m.val; omega) (by change m.val ≤ table.val.length; omega))
      have la : a.val.length = m.val - o.val := la
      have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) table ⟨o,m⟩ = ok (a,back) := cut
      obtain ⟨s,stored,l8,v0,v1⟩ := store_exact a w0 w1 big (by omega)
      obtain ⟨row1,row2,row3⟩ := r
      obtain ⟨old',push,iso⟩ := pushes old (f,p,row2,row3) (by have := rs.property; omega)
      have is1 : (back s).val = table.val.take o.val ++ s.val ++ table.val.drop (o.val + 8) := by
        rw [put,Slice.setSlice!_val]
        have fits : min s.val.length (table.val.length - o.val) = 8 := by omega
        change table.val.setSlice! o.val s.val = _
        simp only [List.setSlice!,fits]
        rw [List.take_of_length_le (l := s.val) (by omega)]
      have len1 : (back s).val.length = size := by rw [is1]; simp; omega
      have outer : ∀ k, k < o.val ∨ o.val + 8 ≤ k → (back s).val[k]? = table.val[k]? := by
        intro k far
        rw [is1]
        rcases far with far | far
        · rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt far]
        · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
          congr 1; simp; omega
      have inner : ∀ k < 8, (back s).val[o.val + k]? = s.val[k]? := by
        intro k near
        rw [is1,List.append_assoc,List.getElem?_append_right (by simp),List.getElem?_append_left (by simp; omega)]
        congr 1; simp; omega
      obtain ⟨res,out,run,lout,keeps,rest⟩ := ih j (back s) old' (by omega) len1 (by rw [iso]; simp; omega)
      have mine : ∀ k < 8, out.val[o.val + k]? = s.val[k]? := by
        intro k near
        rw [keeps _ ?_,inner k near]
        intro j' o' le _ is
        have := apart i.val j' o o' (by omega) is_slot is
        omega
      have w0_ : word big out.val o.val = w0.val := by
        rw [← v0]; exact word_same _ _ _ _ _ (fun m lt => by rw [Nat.zero_add]; exact mine m (by omega))
      have w1_ : word big out.val (o.val + 4) = w1.val := by
        rw [← v1]; exact word_same _ _ _ _ _ (fun m lt => by rw [Nat.add_assoc]; exact mine (4 + m) (by omega))
      refine ⟨res,out,?_,by rw [lout,len1,len],?_,?_⟩
      · rw [rows.fill_loop,again (y := (⟨j,hi⟩,back s,old')) (by
          simp only [rows.fill_loop.body,next,bind_ok,uncurry,get_slot,get_row,lift,add,wadd,enc,plus,wplus,cut,stored,push])]
        exact run
      · intro k away
        rw [keeps k (fun j' o' le lt is => away j' o' (by omega) lt is),outer k (away i.val o (Nat.le_refl _) lr is_slot)]
      · cases res with
        | Err q =>
          obtain ⟨j',o',r',le,hs,hr,isq,bad,before⟩ := rest
          refine ⟨j',o',r',by omega,hs,hr,isq,bad,?_⟩
          intro k o1 r1 lo below h1 h2
          by_cases here : k = i.val
          · subst here
            obtain rfl : o = o1 := by simpa [is_slot] using h1
            obtain rfl : _ = r1 := by simpa [is_row] using h2
            rw [← isp]; exact reach
          · exact before k o1 r1 (by omega) below h1 h2
        | Ok w =>
          obtain ⟨more,isw,lm,every⟩ := rest
          refine ⟨(f,p,row2,row3) :: more,by rw [isw,iso]; simp,by simp; omega,?_⟩
          intro k o1 r1 lo h1 h2
          by_cases here : k = i.val
          · subst here
            obtain rfl : o = o1 := by simpa [is_slot] using h1
            obtain rfl : _ = r1 := by simpa [is_row] using h2
            rw [w0_,w1_,← isp]
            exact ⟨reach,said,f,p,by simp,rfl,named⟩
          · obtain ⟨a1,a2,f1,p1,a3,a4⟩ := every k o1 r1 (by omega) h1 h2
            refine ⟨a1,a2,f1,p1,?_,a4⟩
            rw [show k - i.val = (k - j.val) + 1 by omega,List.getElem?_cons_succ]
            exact a3

theorem fill_exact (table : Slice Std.U8) (addr : Std.U64) (slots : Slice Std.Usize) (rs : Slice Row) (big : Bool)
    (enough : rs.val.length ≤ slots.val.length) (inside : ∀ o ∈ slots.val, o.val + 8 ≤ table.val.length)
    (apart : ∀ (i j : Nat) (a b : Std.Usize), i < j → slots.val[i]? = some a → slots.val[j]? = some b → a.val + 8 ≤ b.val ∨ b.val + 8 ≤ a.val)
    (room : addr.val + table.val.length + 4 ≤ 2 ^ 64) :
    ∃ res out, rows.fill table addr slots rs big = ok (res,out) ∧ Filled addr.val slots.val rs.val big table.val [] 0 res out.val := by
  unfold rows.fill
  exact fill_from addr slots rs big (Slice.len rs) (by simp) enough _ inside apart room rs.val.length 0#usize table
    (alloc.vec.Vec.with_capacity Written (Slice.len rs)) (by simp) rfl (by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new])

#print axioms slots_exact
#print axioms fill_exact
end ExidxBytes
