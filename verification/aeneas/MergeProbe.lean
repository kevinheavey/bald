import MergeLongTable
import MergeEnds
import MergeSplit

/-! The hash table for giant links always answers. It keeps a third of its slots
free, so a probe meets a free one, and it doubles before they run out. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table
variable {σ : Type} [Foreign σ]

/-! ## The bitmap -/

/-- Slot i is marked as occupied. -/
def marked (bits : List Std.U64) (i : Nat) : Bool := ((bits[i/64]?).map fun w => w.val.testBit (i%64)).getD false

theorem marked_set {bits : List Std.U64} {i : Nat} {w v : Std.U64} (at_ : bits[i/64]? = some w) (new : v.val = w.val ||| 2^(i%64)) (j : Nat) :
    marked (bits.set (i/64) v) j = (marked bits j || decide (j = i)) := by
  unfold marked
  have room := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.getElem?_set]
  by_cases word : i/64 = j/64
  · rw [ite_eq_left word,ite_eq_left (by omega),← word,at_]
    simp only [Option.map_some,Option.getD_some,new,Nat.testBit_or,Nat.testBit_two_pow]
    congr 1
    by_cases same : j = i
    · subst same; simp
    · have : i%64 ≠ j%64 := by omega
      simp [same,this]
  · rw [ite_eq_right word]
    have : j ≠ i := fun h => word (by rw [h])
    simp [this]

theorem count_mark {f g : Nat → Bool} {i n : Nat} (lt : i < n) (free : f i = false) (new : ∀ j, g j = (f j || decide (j = i))) :
    (List.range n).countP g = (List.range n).countP f + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_append]
    simp only [List.countP_cons,List.countP_nil,Nat.zero_add]
    by_cases last : i = n
    · subst last
      have : (List.range i).countP g = (List.range i).countP f := List.countP_congr fun j mj => by
        have : j ≠ i := Nat.ne_of_lt (List.mem_range.mp mj)
        simp [new,this]
      rw [this,new i,free]
      simp
    · have ne : n ≠ i := fun h => last h.symm
      rw [ih (by omega),new n]
      simp only [ne,decide_false,Bool.or_false]
      omega

theorem free_slot {f : Nat → Bool} {n : Nat} (few : (List.range n).countP f < n) : ∃ i < n, f i = false := by
  by_contra none_
  have : (List.range n).countP f = (List.range n).length := List.countP_eq_length.mpr fun i mi => by
    by_contra no
    exact none_ ⟨i,List.mem_range.mp mi,by simpa using no⟩
  rw [List.length_range] at this
  omega

/-- How far a probe is from a free slot. -/
noncomputable def distance (f : Nat → Bool) (n i : Nat) : Nat := sInf {d | f ((i + d) % n) = false}

theorem distance_some {f : Nat → Bool} {n : Nat} (free : ∃ i < n, f i = false) {i : Nat} (lt : i < n) :
    f ((i + distance f n i) % n) = false ∧ distance f n i < n := by
  obtain ⟨j,lj,fj⟩ := free
  have mem : (if i ≤ j then j - i else j + n - i) ∈ {d | f ((i + d) % n) = false} := by
    show f ((i + _) % n) = false
    split
    · rw [show i + (j - i) = j by omega,Nat.mod_eq_of_lt lj]; exact fj
    · rw [show i + (j + n - i) = j + n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt lj]; exact fj
  refine ⟨Nat.sInf_mem ⟨_,mem⟩,Nat.lt_of_le_of_lt (Nat.sInf_le mem) ?_⟩
  split <;> omega

theorem distance_next {f : Nat → Bool} {n : Nat} (free : ∃ i < n, f i = false) {i : Nat} (lt : i < n) (taken : f i = true) :
    distance f n ((i + 1) % n) < distance f n i := by
  have here := (distance_some free lt).1
  have some_ : distance f n i ≠ 0 := by
    intro zero
    rw [zero,Nat.add_zero,Nat.mod_eq_of_lt lt,taken] at here
    cases here
  have : distance f n ((i + 1) % n) ≤ distance f n i - 1 := Nat.sInf_le (by
    show f _ = false
    rw [Nat.mod_add_mod,show i + 1 + (distance f n i - 1) = i + distance f n i by omega]
    exact here)
  omega

/-! ## Reading and marking -/

theorem got_returns {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} (lt : i.val < v.val.length) :
    Returns (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i) := by
  unfold Returns
  simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize]
  split
  · rename_i no
    have : v.val[i.val]? = none := by simpa using no
    rw [List.getElem?_eq_getElem lt] at this
    cases this
  · exact ⟨_,rfl⟩

theorem got_mut_returns {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} (lt : i.val < v.val.length) :
    Returns (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i) := by
  obtain ⟨x,run⟩ := got_returns lt
  rw [alloc.vec.Vec.index_slice_index] at run
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold Returns alloc.vec.Vec.index_mut_usize
  rw [run]
  exact ⟨(x,v.set i),by simp⟩

theorem word_of (i : Std.Usize) : ∃ z, i / 64#usize = ok z ∧ z.val = i.val / 64 := UScalar.div_spec i (by decide)

theorem bit_of (i : Std.Usize) : ∃ (z : Std.Usize) (m : Std.U64), i % 64#usize = ok z ∧ z.val = i.val % 64 ∧ 1#u64 <<< z = ok m ∧
    m.val = 2^(i.val % 64) ∧ Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 z) = m := by
  obtain ⟨z,run,eq⟩ := Straight.result (UScalar.rem_spec i (y := 64#usize) (by decide))
  have eq : z.val = i.val % 64 := eq
  have small : z.val < 64 := by rw [eq]; exact Nat.mod_lt _ (by decide)
  have value : (⟨(1#u64 : Std.U64).bv <<< z.val⟩ : Std.U64).val = 2^z.val := by
    show ((1#u64 : Std.U64).bv <<< z.val).toNat = _
    rw [BitVec.toNat_shiftLeft]
    have : (1#u64 : Std.U64).bv.toNat = 1 := rfl
    rw [this,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)
  refine ⟨z,⟨(1#u64 : Std.U64).bv <<< z.val⟩,run,eq,?_,by rw [value,eq],?_⟩
  · show UScalar.shiftLeft_UScalar 1#u64 z = _
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    rw [ite_eq_left (by exact small)]
    rfl
  · have cast : (UScalar.cast .U32 z).val = z.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (small.trans (by decide))
    apply UScalar.eq_of_val_eq
    rw [value]
    show ((1#u64 : Std.U64).bv <<< ((UScalar.cast .U32 z).val % 64)).toNat = _
    rw [cast,Nat.mod_eq_of_lt small]
    exact value

theorem test_bit (w m : Std.U64) (i : Nat) (is : m.val = 2^i) : (w &&& m = 0#u64) ↔ w.val.testBit i = false := by
  rw [UScalar.eq_equiv,UScalar.val_and,is,Nat.and_two_pow]
  have : (0#u64 : Std.U64).val = 0 := rfl
  rw [this]
  have := Nat.two_pow_pos i
  cases w.val.testBit i <;> simp

/-- The next slot of a probe. -/
theorem after_ (i n : Std.Usize) {m : Nat} (pow : n.val = 2^m) (lt : i.val < n.val) (room : n.val < Std.Usize.max) :
    ∃ a b, i + 1#usize = ok a ∧ Std.Usize.wrapping_add i 1#usize = a ∧ n - 1#usize = ok b ∧ Std.Usize.wrapping_sub n 1#usize = b ∧
      (a &&& b).val = (i.val + 1) % n.val := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  obtain ⟨a,r1,w1,s1⟩ := Straight.plusSize i 1#usize (by omega)
  obtain ⟨b,r2,w2,s2⟩ := Straight.minusSize n 1#usize (by omega)
  exact ⟨a,b,r1,w1,r2,w2,by rw [UScalar.val_and,s1,s2,one,pow,Nat.and_two_pow_sub_one_eq_mod]⟩

theorem first_ (h : Std.U64) (n : Std.Usize) {m : Nat} (pow : n.val = 2^m) :
    ∃ b, n - 1#usize = ok b ∧ Std.Usize.wrapping_sub n 1#usize = b ∧ (UScalar.cast .Usize h &&& b).val < n.val := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have := Nat.two_pow_pos m
  obtain ⟨b,r2,w2,s2⟩ := Straight.minusSize n 1#usize (by omega)
  exact ⟨b,r2,w2,by rw [UScalar.val_and,s2,one,pow,Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ this⟩

/-- A table whose marks and slots agree. -/
structure Tidy (slots : Slots) (bits : List Std.U64) (used : Nat) : Prop where
  pow : ∃ m, slots.val.length = 2^m
  words : ∀ i < slots.val.length, i/64 < bits.length
  written : ∀ i < slots.val.length, marked bits i = true → ∃ s, slots.val[i]? = some (some s)
  used : (List.range slots.val.length).countP (marked bits) = used

theorem Tidy.free {slots : Slots} {bits : List Std.U64} {used : Nat} (h : Tidy slots bits used) (few : used < slots.val.length) :
    ∃ i < slots.val.length, marked bits i = false := free_slot (by rw [h.used]; exact few)

/-- A new entry in a free slot. -/
theorem Tidy.add {slots after : Slots} {bits : List Std.U64} {used : Nat} (h : Tidy slots bits used) {i : Nat} (lt : i < slots.val.length)
    (free : marked bits i = false) {w v : Std.U64} (at_ : bits[i/64]? = some w) (new : v.val = w.val ||| 2^(i%64)) {s : Slot}
    (put : after.val = slots.val.set i (some s)) : Tidy after (bits.set (i/64) v) (used + 1) := by
  have length : after.val.length = slots.val.length := by rw [put,List.length_set]
  refine ⟨by rw [length]; exact h.pow,fun j lj => ?_,fun j lj mj => ?_,?_⟩
  · rw [List.length_set]; exact h.words j (by omega)
  · rw [marked_set at_ new] at mj
    rw [put,List.getElem?_set]
    by_cases eq : i = j
    · subst eq; exact ⟨s,by rw [ite_eq_left rfl,ite_eq_left lt]⟩
    · rw [ite_eq_right eq]
      exact h.written j (by omega) (by simpa [Ne.symm eq] using mj)
  · rw [length,count_mark lt free (marked_set at_ new),h.used]

theorem marked_word {bits : List Std.U64} {i : Nat} {w : Std.U64} (at_ : bits[i/64]? = some w) : marked bits i = w.val.testBit (i%64) := by
  unfold marked; rw [at_]; rfl

theorem seek_ends {slots : Slots} {occupied : alloc.vec.Vec Std.U64} {used : Nat} (h : Tidy slots occupied.val used) (few : used < slots.val.length)
    (room : slots.val.length < Std.Usize.max) (index : Std.Usize) (lt : index.val < slots.val.length) :
    Ends (Table.grow_loop0_loop0 slots occupied index) fun i => i.val < slots.val.length ∧ marked occupied.val i.val = false := by
  obtain ⟨m,pow⟩ := h.pow
  have free := h.free few
  unfold Table.grow_loop0_loop0
  refine Ends.loops (fun i : Std.Usize => i.val < slots.val.length) (fun i => distance (marked occupied.val) slots.val.length i.val) ?_ lt
  intro i li
  unfold Table.grow_loop0_loop0.body
  obtain ⟨w,rw_,vw⟩ := word_of i
  obtain ⟨z,b,rz,vz,rb,vb,wb⟩ := bit_of i
  simp only [rw_,bind_ok]
  refine (got_returns (by rw [vw]; exact h.words _ li)).step fun x here => ?_
  have here := got x here
  rw [vw] at here
  have length : (alloc.vec.Vec.len slots).val = slots.val.length := by simp
  obtain ⟨p,q,r1,w1,r2,w2,value⟩ := after_ i (alloc.vec.Vec.len slots) (by rw [length]; exact pow) (by rw [length]; exact li) (by rw [length]; exact room)
  simp only [rz,rb,wb,lift,bind_ok]
  split
  · rename_i yes
    have taken : marked occupied.val i.val = true := by
      rw [marked_word here]
      by_contra no
      have := (test_bit x b _ vb).mpr (by simpa using no)
      rw [this] at yes
      simp at yes
    simp only [r1,w1,r2,w2,lift,bind_ok]
    refine Ends.ret ?_
    dsimp only
    rw [value,length]
    exact ⟨Nat.mod_lt _ (by omega),distance_next free li taken⟩
  · rename_i no
    refine Ends.ret ?_
    refine ⟨li,?_⟩
    rw [marked_word here]
    refine (test_bit x b _ vb).mp ((UScalar.eq_equiv _ _).mpr ?_)
    simpa using no

theorem empty_returns (n : Std.Usize) : Ends (empty_slots n) fun v => v.val = List.replicate n.val none := by
  have each : alloc.vec.Vec.generate (P.Insts.CoreOpsFunctionFnMutTupleMaybeUninit Slot) (n.val - 0)
      (core.mem.maybe_uninit.MaybeUninit.uninit Slot) = ok (List.replicate (n.val - 0) none) :=
    alloc.vec.Vec.generate.constant _ _ _ _ rfl
  have made := alloc.vec.Vec.resize_with.eq _ (alloc.vec.Vec.with_capacity (Option Slot) n) n _ each (List.length_replicate ..)
  have made : empty_slots n = _ := made
  exact ⟨_,made,by simp [alloc.vec.Vec.with_capacity]⟩

theorem byte_returns {T : Type} {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)}
    (few : it.count.val < Std.Usize.max) :
    Returns (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  obtain ⟨x,run⟩ := element_returns it.iter
  have run : (core.iter.traits.iterator.IteratorSliceIter T).next it.iter = ok x := run
  obtain ⟨z,add,_,_⟩ := Straight.plusSize it.count 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  obtain ⟨o,rest⟩ := x
  unfold Returns
  rw [run]
  cases o with
  | none => simp only [bind_ok]; exact ⟨_,rfl⟩
  | some y => simp only [bind_ok,add]; exact ⟨_,rfl⟩

theorem start_number {T : Type} (s : Slice T) : ∃ it, core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.traits.iterator.IteratorSliceIter T) ⟨s,0⟩ = ok it ∧ it.iter = ⟨s,0⟩ ∧ it.count.val = 0 := by
  obtain ⟨e,run,eq,zero⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec (core.iter.traits.iterator.IteratorSliceIter T) ⟨s,0⟩)
  exact ⟨e,run,eq,by simpa using congrArg UScalar.val zero⟩

/-- A table of twice the size with the same entries. -/
theorem grow_ends (t : Table) (h : Tidy t.slots t.occupied.val t.used.val) (some_ : 0 < t.slots.val.length)
    (room : 2 * t.slots.val.length < Std.Usize.max) :
    Ends (Table.grow t) fun r => r.slots.val.length = 2 * t.slots.val.length ∧ r.used = t.used ∧ Tidy r.slots r.occupied.val r.used.val := by
  obtain ⟨m,pow⟩ := h.pow
  unfold Table.grow
  have length : (alloc.vec.Vec.len t.slots).val = t.slots.val.length := by simp
  have two : (2#usize : Std.Usize).val = 2 := rfl
  -- The new table is empty and twice as long.
  obtain ⟨n,run,_,double⟩ := Straight.timesSize (alloc.vec.Vec.len t.slots) 2#usize (by rw [two]; omega)
  have made : Usize.checked_mul (alloc.vec.Vec.len t.slots) 2#usize = some n := by
    have run : UScalar.mul (alloc.vec.Vec.len t.slots) 2#usize = ok n := run
    show Option.ofResult (UScalar.mul _ _) = _
    rw [run]; rfl
  simp only [made,lift,bind_ok,core.option.Option.expect,ofOption]
  refine Ends.step (empty_returns n) fun slots fresh_ => ?_
  have long_ : slots.val.length = 2 * t.slots.val.length := by rw [fresh_,List.length_replicate,double,length,two,Nat.mul_comm]
  have length' : (alloc.vec.Vec.len slots).val = slots.val.length := by simp
  obtain ⟨c,ceil,vc⟩ : ∃ c, core.num.Usize.div_ceil (alloc.vec.Vec.len slots) 64#usize = ok c ∧ ∀ i < slots.val.length, i/64 < c.val := by
    unfold core.num.Usize.div_ceil UScalar.div_ceil
    rw [_root_.dite_eq_right (by decide)]
    refine ⟨_,rfl,fun i lt => ?_⟩
    show _ < (alloc.vec.Vec.len slots).val ⌈/⌉ 64
    rw [length',Nat.ceilDiv_eq_add_pred_div]
    omega
  simp only [ceil,bind_ok]
  refine Ends.step (mid := fun v : alloc.vec.Vec Std.U64 => v.val = List.replicate c.val 0#u64) ?_ fun occupied zero => ?_
  · obtain ⟨v,run,eq,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 c rfl)
    exact ⟨v,run,eq⟩
  have none_ (i : Nat) : marked occupied.val i = false := by
    unfold marked
    rw [zero,List.getElem?_replicate]
    split <;> simp
  have source : (alloc.vec.Vec.deref t.slots).val = t.slots.val := by simp [alloc.vec.Vec.deref]
  refine Ends.step (mid := fun it => it = ⟨alloc.vec.Vec.deref t.slots,0⟩) ⟨_,rfl,rfl⟩ fun it eq => ?_
  subst eq
  obtain ⟨it,start,place,number⟩ := start_number (alloc.vec.Vec.deref t.slots)
  simp only [start,bind_ok]
  refine Ends.step (mid := fun r : Slots × alloc.vec.Vec Std.U64 => r.1.val.length = 2 * t.slots.val.length ∧ Tidy r.1 r.2.val t.used.val) ?_
    fun r ⟨size,sound⟩ => Ends.ret ⟨size,rfl,sound⟩
  unfold Table.grow_loop0
  refine Ends.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option Slot)) × Slots × alloc.vec.Vec Std.U64 =>
    ∃ k, x.1.iter = ⟨alloc.vec.Vec.deref t.slots,k⟩ ∧ x.1.count.val = k ∧ k ≤ t.slots.val.length ∧ x.2.1.val.length = 2 * t.slots.val.length ∧
      Tidy x.2.1 x.2.2.val ((List.range k).countP (marked t.occupied.val))) (fun x => t.slots.val.length - x.1.iter.i) ?_
    ⟨0,place,number,Nat.zero_le _,long_,?_⟩
  rotate_left
  · refine ⟨⟨m+1,?_⟩,fun i lt => ?_,fun i _ no => ?_,?_⟩
    · show slots.val.length = _
      rw [long_,pow,Nat.pow_succ,Nat.mul_comm]
    · show _ < occupied.val.length
      rw [zero,List.length_replicate]
      exact vc i lt
    · have no : marked occupied.val i = true := no
      rw [none_ i] at no
      cases no
    · rw [List.range_zero,List.countP_nil]
      refine List.countP_eq_zero.mpr fun i _ => ?_
      show ¬marked occupied.val i = true
      rw [none_ i]; simp
  rintro ⟨it,slots,occupied⟩ ⟨k,place,number,within,size,sound⟩
  dsimp only at place number size sound
  dsimp only [uncurry]
  unfold Table.grow_loop0.body
  have := t.slots.property
  refine (byte_returns (by omega)).step fun x next => ?_
  obtain ⟨stop,go⟩ := (next_byte place number).gives' x next
  rw [source] at stop go
  obtain ⟨o,it1⟩ := x
  cases o with
  | none =>
    obtain rfl := le_antisymm within (stop rfl)
    refine Ends.ret ?_
    exact ⟨size,by rw [← h.used]; exact sound⟩
  | some p =>
    obtain ⟨old,slot⟩ := p
    obtain ⟨index_,here,place1,number1⟩ := go _ rfl
    dsimp only at index_ here place1 number1 ⊢
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨w,rw_,vw⟩ := word_of old
    obtain ⟨z,b,rz,vz,rb,vb,wb⟩ := bit_of old
    rw [index_] at vw vb
    refine Ends.step (mid := fun q => q = w) ⟨w,rw_,rfl⟩ fun q eq => ?_
    subst eq
    refine (got_returns (by rw [vw]; exact h.words _ lt)).step fun x read => ?_
    have read := got x read
    rw [vw] at read
    simp only [rz,rb,wb,lift,bind_ok]
    have seen : marked t.occupied.val k = x.val.testBit (k%64) := marked_word read
    split
    · rename_i free
      have free := (test_bit x b _ vb).mp free
      refine Ends.ret ?_
      refine ⟨⟨k+1,place1,number1,lt,size,?_⟩,by dsimp only; rw [place1,place]; dsimp only; omega⟩
      dsimp only
      rw [List.range_succ,List.countP_append]
      simpa [seen,free] using sound
    · rename_i taken
      have taken : marked t.occupied.val k = true := by
        rw [seen]
        by_contra no
        exact taken ((test_bit x b _ vb).mpr (by simpa using no))
      obtain ⟨s,hs⟩ := h.written k lt taken
      rw [here] at hs
      obtain rfl : slot = some s := by simpa using hs
      simp only [core.mem.maybe_uninit.MaybeUninit.assume_init_ref,bind_ok]
      have some' : 0 < slots.val.length := by omega
      obtain ⟨m',pow'⟩ := sound.pow
      have length'' : (alloc.vec.Vec.len slots).val = slots.val.length := by simp
      obtain ⟨q,r2,w2,small⟩ := first_ s.hash (alloc.vec.Vec.len slots) (by rw [length'']; exact pow')
      rw [length''] at small
      simp only [r2,w2,lift,bind_ok]
      have few : (List.range k).countP (marked t.occupied.val) < slots.val.length := by
        have : (List.range k).countP (marked t.occupied.val) ≤ (List.range k).length := List.countP_le_length
        rw [List.length_range] at this
        omega
      refine Ends.step (seek_ends sound few (by omega) _ small) fun i ⟨li,fi⟩ => ?_
      obtain ⟨w',rw',vw'⟩ := word_of i
      obtain ⟨z',b',rz',vz',rb',vb',wb'⟩ := bit_of i
      refine (got_mut_returns li).step fun cell cell_ => ?_
      obtain ⟨_,set⟩ := got_mut cell cell_
      obtain ⟨mu,back⟩ := cell
      simp only [core.mem.maybe_uninit.MaybeUninit.write,rz',rb',wb',rw',lift,bind_ok]
      refine (got_mut_returns (by rw [vw']; exact sound.words _ li)).step fun cell cell_ => ?_
      obtain ⟨read',set'⟩ := got_mut cell cell_
      obtain ⟨word,back'⟩ := cell
      dsimp only at set set' read' ⊢
      refine Ends.ret ?_
      refine ⟨⟨k+1,place1,number1,lt,by dsimp only; rw [set,List.length_set]; exact size,?_⟩,by dsimp only; rw [place1,place]; dsimp only; omega⟩
      dsimp only
      rw [set',vw',List.range_succ,List.countP_append]
      simp only [List.countP_cons,List.countP_nil,taken,Nat.zero_add,ite_true]
      exact sound.add li fi (by rw [← vw']; exact read') (by rw [UScalar.val_or,vb']) (set _)

theorem align_returns (v al : Std.U64) (pow : ∃ k, al.val = 2^k) : Returns (bald_arithmetic.align_up_pow2 v al) := by
  obtain ⟨k,eq⟩ := pow
  have some_ : 0 < al.val := by rw [eq]; positivity
  obtain ⟨m,run,wraps,_⟩ := Straight.minus64 al 1#u64 (by have : (1#u64 : Std.U64).val = 1 := rfl; omega)
  have two : core.num.U64.is_power_of_two al = ok true := by
    show ok (decide _) = _
    rw [decide_eq_true ⟨k,eq⟩]
  unfold bald_arithmetic.align_up_pow2 Returns
  simp only [two,run,wraps,massert,ite_true,lift,bind_ok]
  exact ⟨_,rfl⟩

/-- The end of a shard has room for this fragment. -/
def Fits (top align : Std.U64) (n : Nat) : Prop := top.val + align.val + n < 2^63

theorem get_or_insert_ends (check : Bool) (t : Table) (hash hash2 : Std.U64) (fragment : Slice Std.U8) (align top : Std.U64)
    (h : Tidy t.slots t.occupied.val t.used.val) (least : 4 ≤ t.slots.val.length) (few : t.used.val < t.slots.val.length)
    (room : 2 * t.slots.val.length < Std.Usize.max) (limit : 6 * t.used.val + 8 < Std.Usize.max) (pow : ∃ k, align.val = 2^k)
    (fits : Fits top align fragment.val.length) :
    Ends (Table.get_or_insert check t (hash,hash2) fragment align top) fun r => Tidy r.2.1.slots r.2.1.occupied.val r.2.1.used.val ∧
      4 ≤ r.2.1.slots.val.length ∧ r.2.1.used.val < r.2.1.slots.val.length ∧ 2 * r.2.1.slots.val.length < Std.Usize.max ∧
      r.2.1.used.val ≤ t.used.val + 1 := by
  have start_ := Nat.two_pow_pos
  have length (v : Slots) : (alloc.vec.Vec.len v).val = v.val.length := by simp
  have two : (2#usize : Std.Usize).val = 2 := rfl
  have three : (3#usize : Std.Usize).val = 3 := rfl
  have one : (1#usize : Std.Usize).val = 1 := rfl
  unfold Table.get_or_insert
  obtain ⟨m,pow_⟩ := h.pow
  obtain ⟨q,r1,w1,small⟩ := first_ hash (alloc.vec.Vec.len t.slots) (by rw [length]; exact pow_)
  rw [length] at small
  simp only [r1,w1,lift,bind_ok]
  refine Ends.step (mid := fun r : Std.U64 × Bool × Slots × alloc.vec.Vec Std.U64 × Std.Usize × Std.U64 => Tidy r.2.2.1 r.2.2.2.1.val r.2.2.2.2.1.val ∧
      4 ≤ r.2.2.1.val.length ∧ r.2.2.2.2.1.val < r.2.2.1.val.length ∧ 2 * r.2.2.1.val.length < Std.Usize.max ∧ r.2.2.2.2.1.val ≤ t.used.val + 1) ?_
    fun r done_ => Ends.ret done_
  unfold Table.get_or_insert_loop
  -- A full table grows once. After that each round comes closer to a free slot.
  refine Ends.loops (fun x : Slots × alloc.vec.Vec Std.U64 × Std.Usize × Std.Usize => Tidy x.1 x.2.1.val x.2.2.1.val ∧ 4 ≤ x.1.val.length ∧
      x.2.2.1.val < x.1.val.length ∧ 2 * x.1.val.length < Std.Usize.max ∧ x.2.2.1 = t.used ∧ x.2.2.2.val < x.1.val.length)
    (fun x => (if x.1.val.length * 2 / 3 ≤ x.2.2.1.val then 3 * x.1.val.length else 0) + distance (marked x.2.1.val) x.1.val.length x.2.2.2.val) ?_
    ⟨h,least,few,room,rfl,small⟩
  rintro ⟨v,bits,used,index⟩ ⟨sound,least,few,room,rfl,li⟩
  dsimp only at sound least few room li
  dsimp only [uncurry]
  unfold Table.get_or_insert_loop.body
  obtain ⟨w,rw_,vw⟩ := word_of index
  obtain ⟨z,b,rz,vz,rb,vb,wb⟩ := bit_of index
  refine Ends.step (mid := fun q => q = w) ⟨w,rw_,rfl⟩ fun q eq => ?_
  subst eq
  refine (got_returns (by rw [vw]; exact sound.words _ li)).step fun x read => ?_
  have read := got x read
  rw [vw] at read
  simp only [rz,rb,wb,lift,bind_ok]
  have seen : marked bits.val index.val = x.val.testBit (index.val%64) := marked_word read
  obtain ⟨m,pow_⟩ := sound.pow
  obtain ⟨p,q',a1,b1,a2,b2,value⟩ := after_ index (alloc.vec.Vec.len v) (by rw [length]; exact pow_) (by rw [length]; exact li) (by rw [length]; omega)
  rw [length] at value
  split
  · rename_i zero
    have free := (test_bit x b _ vb).mp zero
    rw [← seen] at free
    obtain ⟨d,e1,e2,e3⟩ := Straight.timesSize (alloc.vec.Vec.len v) 2#usize (by rw [length,two]; omega)
    obtain ⟨c,f1,f2⟩ := UScalar.div_spec d (y := 3#usize) (by decide)
    have f2 : c.val = v.val.length * 2 / 3 := by rw [f2,e3,length,two,three]
    simp only [e1,e2,lift,bind_ok]
    refine Ends.step (mid := fun q => q = c) ⟨c,f1,rfl⟩ fun q eq => ?_
    subst eq
    split
    · rename_i full
      have full : v.val.length * 2 / 3 ≤ t.used.val := by
        rw [← f2]; simpa [UScalar.le_equiv] using full
      refine Ends.step (grow_ends ⟨v,bits,t.used⟩ sound (by dsimp only; omega) (by dsimp only; omega)) fun g ⟨size,same,sound'⟩ => ?_
      dsimp only at size same
      obtain ⟨m',pow'⟩ := sound'.pow
      obtain ⟨q2,r2,w2,small'⟩ := first_ hash (alloc.vec.Vec.len g.slots) (by rw [length]; exact pow')
      rw [length] at small'
      simp only [r2,w2,lift,bind_ok]
      refine Ends.ret ?_
      dsimp only
      have few' : g.used.val < g.slots.val.length := by rw [same]; omega
      refine ⟨⟨sound',by omega,few',by omega,same,small'⟩,?_⟩
      have near := (distance_some (sound'.free few') small').2
      rw [ite_eq_left full,ite_eq_right (by rw [same]; omega)]
      omega
    · rename_i open_
      have open_ : t.used.val < v.val.length * 2 / 3 := by
        by_contra no
        exact open_ (by rw [ge_iff_le,UScalar.le_equiv,f2]; omega)
      refine (align_returns top align pow).step fun out up => ?_
      unfold Fits at fits
      obtain ⟨_,near,_⟩ := align_up_exact top align pow (by omega) out up
      have frag : (UScalar.cast .U64 (Slice.len fragment)).val = fragment.val.length := by
        rw [UScalar.cast_val_eq]
        have : (Slice.len fragment).val = fragment.val.length := by simp
        rw [this]
        exact Nat.mod_eq_of_lt (by show _ < 2^64; omega)
      obtain ⟨end_,g1,g2,_⟩ := Straight.plus64 out (UScalar.cast .U64 (Slice.len fragment)) (by rw [frag]; scalar_tac)
      simp only [g1,g2,lift,bind_ok]
      refine (got_mut_returns li).step fun cell cell_ => ?_
      obtain ⟨_,set⟩ := got_mut cell cell_
      obtain ⟨mu,back⟩ := cell
      simp only [core.mem.maybe_uninit.MaybeUninit.write,bind_ok]
      refine (got_mut_returns (by rw [vw]; exact sound.words _ li)).step fun cell cell_ => ?_
      obtain ⟨read',set'⟩ := got_mut cell cell_
      obtain ⟨word,back'⟩ := cell
      obtain ⟨n1,h1,h2,h3⟩ := Straight.plusSize t.used 1#usize (by rw [one]; omega)
      rw [one] at h3
      dsimp only at set set' read' ⊢
      simp only [h1,h2,lift,bind_ok]
      refine Ends.ret ?_
      dsimp only
      have size : (back (some ⟨hash,hash2,UScalar.cast .U32 (Slice.len fragment),UScalar.cast .U32 out⟩)).val.length = v.val.length := by
        rw [set,List.length_set]
      refine ⟨?_,by rw [size]; exact least,by rw [size]; omega,by rw [size]; exact room,by omega⟩
      rw [set',vw,h3]
      exact sound.add li free (by rw [← vw]; exact read') (by rw [UScalar.val_or,vb]) (set _)
  · rename_i some_
    have taken : marked bits.val index.val = true := by
      rw [seen]
      by_contra no
      exact some_ ((test_bit x b _ vb).mpr (by simpa using no))
    have free := sound.free few
    obtain ⟨s,hs⟩ := sound.written _ li taken
    refine (got_returns li).step fun mu at_ => ?_
    have at_ := got mu at_
    rw [hs] at at_
    obtain rfl : some s = mu := by simpa using at_
    -- Every way to go on takes the next slot.
    have on : (Tidy v bits.val t.used.val ∧ 4 ≤ v.val.length ∧ t.used.val < v.val.length ∧ 2 * v.val.length < Std.Usize.max ∧ t.used = t.used ∧
        (p &&& q').val < v.val.length) ∧
          (if v.val.length * 2 / 3 ≤ t.used.val then 3 * v.val.length else 0) + distance (marked bits.val) v.val.length (p &&& q').val <
            (if v.val.length * 2 / 3 ≤ t.used.val then 3 * v.val.length else 0) + distance (marked bits.val) v.val.length index.val := by
      rw [value]
      have := distance_next free li taken
      exact ⟨⟨sound,least,few,room,rfl,Nat.mod_lt _ (by omega)⟩,by omega⟩
    have stay : Tidy v bits.val t.used.val ∧ 4 ≤ v.val.length ∧ t.used.val < v.val.length ∧ 2 * v.val.length < Std.Usize.max ∧
        t.used.val ≤ t.used.val + 1 := ⟨sound,least,few,room,Nat.le_succ _⟩
    obtain ⟨o,k1,k2,_⟩ := Straight.minus64 align 1#u64 (by
      obtain ⟨n,eq⟩ := pow
      have := Nat.two_pow_pos n
      have : (1#u64 : Std.U64).val = 1 := rfl
      omega)
    simp only [core.mem.maybe_uninit.MaybeUninit.assume_init_ref,a1,b1,a2,b2,k1,k2,lift,bind_ok]
    split
    swap
    · refine Ends.ret ?_
      exact on
    split
    swap
    · refine Ends.ret ?_
      exact on
    split
    swap
    · refine Ends.ret ?_
      exact on
    split
    swap
    · exact Ends.ret stay
    split
    swap
    · refine Ends.ret ?_
      exact on
    exact Ends.ret stay

theorem ceil_pow (n : Nat) (big : 2 ≤ n) : (∃ k, UScalar.ceilPow2 n = 2^k) ∧ n ≤ UScalar.ceilPow2 n ∧ UScalar.ceilPow2 n < 2 * n := by
  unfold UScalar.ceilPow2
  rw [ite_eq_right (by omega)]
  have some_ : n - 1 ≠ 0 := by omega
  have low := Nat.log2_self_le some_
  have high : n - 1 < 2^((n-1).log2 + 1) := Nat.lt_log2_self
  refine ⟨⟨_,rfl⟩,by omega,?_⟩
  rw [Nat.pow_succ]
  omega

theorem unmarked (n i : Nat) : marked (List.replicate n 0#u64) i = false := by
  unfold marked
  cases at_ : (List.replicate n (0#u64 : Std.U64))[i/64]? with
  | none => rfl
  | some w =>
    have := (List.mem_replicate.mp (List.mem_of_getElem? at_)).2
    subst this
    show Nat.testBit 0 _ = false
    exact Nat.zero_testBit _

/-- A new table is empty, and has room for twice the expected entries. -/
theorem capacity_ends (n : Std.Usize) (small : 4 * n.val + 32 < Std.Usize.max) :
    Ends (Table.with_capacity n) fun t => Tidy t.slots t.occupied.val t.used.val ∧ t.used.val = 0 ∧ t.slots.val = List.replicate t.slots.val.length none ∧
      16 ≤ t.slots.val.length ∧ 2 * n.val ≤ t.slots.val.length ∧ t.slots.val.length < 4 * n.val + 32 := by
  have two : (2#usize : Std.Usize).val = 2 := rfl
  have sixteen : (16#usize : Std.Usize).val = 16 := rfl
  have sixty : (64#usize : Std.Usize).val = 64 := rfl
  have most : UScalar.max .Usize = Std.Usize.max := by rw [UScalar.max_def,Std.Usize.max_def,Std.Usize.numBits_def]
  unfold Table.with_capacity
  simp only [lift,bind_ok]
  have double : (Usize.saturating_mul n 2#usize).val = 2 * n.val := by
    have := UScalar.saturating_mul_val_eq n 2#usize
    rw [two,most] at this
    have eq : (Usize.saturating_mul n 2#usize).val = min Std.Usize.max (n.val * 2) := this
    omega
  have least : (core.cmp.impls.OrdUsize.max (Usize.saturating_mul n 2#usize) 16#usize).val = max (2 * n.val) 16 := by
    simp only [core.cmp.impls.OrdUsize.max]
    split <;> (rename_i h; rw [UScalar.lt_equiv] at h; omega)
  generalize core.cmp.impls.OrdUsize.max (Usize.saturating_mul n 2#usize) 16#usize = wanted at least
  obtain ⟨⟨k,pow⟩,up,near⟩ := ceil_pow wanted.val (by omega)
  obtain ⟨b,made,eq⟩ := Straight.result (UScalar.next_power_of_two.spec wanted (by
    have top : Std.Usize.max < 2^UScalarTy.Usize.numBits := by
      rw [Std.Usize.max_def,Std.Usize.numBits_def]
      have := Nat.two_pow_pos UScalarTy.Usize.numBits
      omega
    omega))
  have made : core.num.Usize.next_power_of_two wanted = ok b := made
  simp only [made,bind_ok]
  refine Ends.step (empty_returns b) fun slots empty => ?_
  obtain ⟨w,ran,enough,_⟩ := Straight.result (UScalar.div_ceil.spec_bounds b 64#usize (by decide))
  have ran : core.num.Usize.div_ceil b 64#usize = ok w := ran
  simp only [ran,bind_ok]
  obtain ⟨bits,filled,all,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 w rfl)
  simp only [filled,bind_ok]
  have length : slots.val.length = b.val := by rw [empty,List.length_replicate]
  rw [sixty] at enough
  refine Ends.ret ⟨⟨⟨k,by dsimp only; rw [length,eq,pow]⟩,fun i lt => ?_,fun i _ m => ?_,?_⟩,rfl,by dsimp only; rw [length]; exact empty,
    by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · dsimp only at lt ⊢
    rw [all,List.length_replicate]
    omega
  · dsimp only at m
    rw [all,unmarked] at m
    cases m
  · dsimp only
    rw [all]
    exact List.countP_eq_zero.mpr fun i _ => by rw [unmarked]; simp

#print axioms capacity_ends
#print axioms grow_ends
#print axioms get_or_insert_ends
#print axioms distance_next
#print axioms seek_ends
end bald_layout_bin_merge_dedup
