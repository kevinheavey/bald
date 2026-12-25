import SharedSuffixes

/-! The names of the dynamic symbols after `compact_ordered` has joined those that are ends of others. Each symbol's offset still leads to its
own name with its NUL, and what is in the table before the names stays. This holds for every order of the names, so the sort that
`compact_symbol_names` does first only has to keep each name once. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_dyn_gnu_order
open bald_layout_types (DynStringOffset)
open PartialLoop (Gives)
open SharedSuffixes
namespace CompactNames
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The names follow each other up to the end of the table. -/
def Laid (offsets : List DynStringOffset) (len : Nat) : Prop :=
  ∀ i o, offsets[i]? = some o → at_ o ≤ stop offsets len i ∧ stop offsets len i ≤ len

/-- The offset of name `i` leads to these bytes. -/
def Holds (table : List Std.U8) (offsets : List DynStringOffset) (i : Nat) (t : List Std.U8) : Prop :=
  ∃ o, offsets[i]? = some o ∧ t <+: table.drop (at_ o)

/-- Where the names from `k` on start. -/
def low (offsets : List DynStringOffset) (len k : Nat) : Nat := (offsets[k]?.map at_).getD len

theorem packed {x : Std.Usize} (small : x.val < 2^32) : Gives (DynStringOffset.from_usize_unchecked x) fun o => at_ o = x.val := by
  intro o ran
  unfold DynStringOffset.from_usize_unchecked at ran
  have ran : UScalar.cast .U32 x = o := by
    first
    | simpa [lift] using ran
    | simp only [lift,bind_ok,bind_tc_ok] at ran
      obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
      simpa using ran
  subst ran
  show (UScalar.cast .U32 x : Std.U32).val = x.val
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

theorem zero_bit {n : Nat} (small : n < 64) {w z : Std.U64} (z_ : z.bv = 1#64 <<< n) : w &&& z = 0#u64 ↔ ¬ bit w n := by
  rw [UScalar.eq_equiv_bv_eq]
  show w.bv &&& z.bv = 0#64 ↔ _
  rw [z_]
  constructor
  · intro zero on
    have := congrArg (·.getLsbD n) zero
    have on' : w.bv.getLsbD n = true := on
    simp only [BitVec.getLsbD_and,on',Bool.true_and,BitVec.getLsbD_zero] at this
    simp [BitVec.getLsbD_shiftLeft,small] at this
  · intro off
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,BitVec.getLsbD_zero]
    by_cases same : i = n
    · subst same; simpa [bit] using fun h => absurd h off
    · by_cases le : i < n
      · simp [le]
      · simp [show i - n ≠ 0 by omega]

/-- What `copy_within` leaves: the piece at its new place, and nothing else has changed. -/
theorem copied (b : Slice Std.U8) (s e w : Std.Usize) :
    Gives (core.slice.Slice.copy_within (core.ops.range.BoundsRange Std.Usize) core.marker.CopyU8 b ⟨s,e⟩ w) fun r =>
      r.val = b.val.take w.val ++ (b.val.take e.val).drop s.val ++ b.val.drop (w.val + (e.val - s.val)) := by
  intro r ran
  unfold core.slice.Slice.copy_within at ran
  simp only [core.ops.range.BoundsRange,core.ops.range.BoundsRange.start_bound,core.ops.range.BoundsRange.end_bound,bind_ok,bind_tc_ok] at ran
  split at ran
  · rename_i h
    obtain rfl := (show _ = r by simpa using ran)
    rw [Slice.from_val]
    have len : ((b.val.take e.val).drop s.val).length = e.val - s.val := by simp; omega
    unfold List.setSlice!
    simp only [len]
    rw [Nat.min_eq_left (by omega),List.take_of_length_le (l := (b.val.take e.val).drop s.val) (by omega)]
  · simp at ran

/-- The state of the move before name `k`. -/
structure Moved (b : List Std.U8) (o : List DynStringOffset) (shared : Std.U64) (first k : Nat) (b1 : List Std.U8) (o1 : List DynStringOffset) (w : Nat) : Prop where
  size : b1.length = b.length
  count : o1.length = o.length
  above : first ≤ w
  below : w ≤ low o b.length k
  ahead : ∀ j, k ≤ j → o1[j]? = o[j]?
  rest : b1.drop (low o b.length k) = b.drop (low o b.length k)
  front : b1.take first = b.take first
  done_ : ∀ i, i < k → i < o.length → ¬ bit shared i → Holds (b1.take w) o1 i (text b o i)

theorem step_shared {b o shared first k b1 o1 w} (laid : Laid o b.length) (lt : k < o.length) (m : Moved b o shared first k b1 o1 w)
    (on : bit shared k) : Moved b o shared first (k+1) b1 o1 w := by
  have le : low o b.length k ≤ low o b.length (k+1) := by
    have := (laid k _ (List.getElem?_eq_getElem lt)).1
    simpa [low,stop,List.getElem?_eq_getElem lt] using this
  refine ⟨m.size,m.count,m.above,m.below.trans le,fun j h => m.ahead j (by omega),?_,m.front,fun i h n off => ?_⟩
  · have := congrArg (List.drop (low o b.length (k+1) - low o b.length k)) m.rest
    simpa [List.drop_drop,Nat.add_sub_cancel' le] using this
  · by_cases same : i = k
    · exact absurd (same ▸ on) off
    · exact m.done_ i (by omega) n off

theorem step_kept {b o shared first k b1 o1 w} (laid : Laid o b.length) (lt : k < o.length) (m : Moved b o shared first k b1 o1 w)
    {b2 : List Std.U8} {p : DynStringOffset} (p_ : at_ p = w)
    (b2_ : b2 = b1.take w ++ (b1.take (stop o b.length k)).drop (low o b.length k) ++ b1.drop (w + (stop o b.length k - low o b.length k))) :
    Moved b o shared first (k+1) b2 (o1.set k p) (w + (stop o b.length k - low o b.length k)) := by
  have at_k := List.getElem?_eq_getElem lt
  obtain ⟨le,top⟩ := laid k _ at_k
  have low_ : low o b.length k = at_ o[k] := by simp [low,at_k]
  have low' : low o b.length (k+1) = stop o b.length k := rfl
  rw [← low_] at le
  have size := m.size
  have below := m.below
  have above := m.above
  have piece : (b1.take (stop o b.length k)).drop (low o b.length k) = text b o k := by
    have : text b o k = (b.take (stop o b.length k)).drop (low o b.length k) := by simp [text,at_k,low_]
    rw [this,List.drop_take,List.drop_take,m.rest]
  have long : (text b o k).length = stop o b.length k - low o b.length k := by
    rw [← piece]; simp; omega
  rw [piece] at b2_
  have firstw : (b1.take w).length = w := by simp; omega
  have cut : b2.take (w + (stop o b.length k - low o b.length k)) = b1.take w ++ text b o k := by
    rw [b2_]; exact List.take_left' (by simp [long]; omega)
  refine ⟨?_,by simp [m.count],by omega,by omega,fun j h => ?_,?_,?_,fun i h n off => ?_⟩
  · rw [b2_]; simp [long]; omega
  · rw [List.getElem?_set_ne (by omega)]; exact m.ahead j (by omega)
  · rw [low']
    have back : b2.drop (stop o b.length k) = b1.drop (stop o b.length k) := by
      rw [b2_,List.drop_append,List.drop_eq_nil_of_le (by simp [long]; omega),List.nil_append,List.drop_drop]
      congr 1
      simp [long]; omega
    rw [back]
    have := congrArg (List.drop (stop o b.length k - low o b.length k)) m.rest
    simpa [List.drop_drop,Nat.add_sub_cancel' le] using this
  · rw [b2_,List.append_assoc,List.take_append_of_le_length (by omega),List.take_take,Nat.min_eq_left above]
    exact m.front
  · rw [cut]
    by_cases same : i = k
    · subst same
      refine ⟨p,List.getElem?_set_self (by rw [m.count]; exact lt),?_⟩
      rw [p_,List.drop_left' firstw]
    · obtain ⟨q,q_,has⟩ := m.done_ i (by omega) n off
      refine ⟨q,by rw [List.getElem?_set_ne (Ne.symm same)]; exact q_,has.trans ?_⟩
      rw [List.drop_append]
      exact List.prefix_append _ _

theorem move_is (b : Slice Std.U8) (o : Slice DynStringOffset) (shared : Std.U64) (few : o.val.length ≤ 64) (small : b.val.length < 2^32)
    (laid : Laid o.val b.val.length) :
    Gives (suffixes.move_survivors b o shared) fun r => ∃ first, o.val[0]? = some first ∧
      Moved b.val o.val shared (at_ first) o.val.length r.2.1.val r.2.2.val r.1.val := by
  unfold suffixes.move_survivors
  refine Gives.step fun first first_ => ?_
  have first_ := got first first_
  obtain ⟨w,run,w_⟩ := index_ first
  simp only [run,bind_ok,bind_tc_ok]
  unfold suffixes.move_survivors_loop
  refine Gives.imp (p := fun r => Moved b.val o.val shared (at_ first) o.val.length r.2.1.val r.2.2.val r.1.val) ?_
    fun r m => ⟨first,by simpa using first_,m⟩
  refine Gives.loops (inv := fun (iter,b1,o1,w) => iter.end = Slice.len o ∧ iter.start.val ≤ o.val.length ∧
      Moved b.val o.val shared (at_ first) iter.start.val b1.val o1.val w.val) ?_
    ⟨rfl,Nat.zero_le _,⟨rfl,rfl,w_.ge,by simp at first_; simp [low,first_,w_],fun _ _ => rfl,rfl,rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  intro ⟨iter,b1,o1,w⟩ ⟨last,le,m⟩
  obtain ⟨k,n⟩ := iter
  dsimp only at last le m
  subst last
  unfold suffixes.move_survivors_loop.body
  have n_ : (Slice.len o).val = o.val.length := by simp
  by_cases lt : k.val < (Slice.len o).val
  · obtain ⟨k1,k1_,next⟩ := LoopRounds.number k _ lt
    rw [n_] at lt
    simp only [next,bind_ok,bind_tc_ok]
    have at_k := List.getElem?_eq_getElem lt
    have low_ : low o.val b.val.length k.val = at_ o.val[k.val] := by simp [low,at_k]
    have k_ : (UScalar.cast .U32 k : Std.U32).val = k.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    simp only [lift,bind_ok,bind_tc_ok]
    first
    | refine Gives.step (m := (1#u64 <<< k : Result Std.U64)) fun z shifted => ?_
      have z_ : z.bv = 1#64 <<< k.val := by
        have : (1#u64 <<< k : Result Std.U64) = ok ⟨1#64 <<< k.val⟩ := by
          change UScalar.shiftLeft 1#u64 k.val = _
          simp only [UScalar.shiftLeft,show k.val < UScalarTy.U64.numBits by simp only [UScalarTy.numBits]; omega,ite_true]
          rfl
        rw [this] at shifted
        exact (congrArg UScalar.bv (by simpa using shifted : (⟨1#64 <<< k.val⟩ : Std.U64) = z)).symm
    | have z_ : (Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 k)).bv = 1#64 <<< k.val := by
        rw [Straight.shlU64By _ _ (by rw [k_]; omega),k_]; rfl
      change Gives (if shared &&& Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 k) = 0#u64 then _ else _) _
      generalize Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 k) = z at z_ ⊢
    have off := zero_bit (w := shared) (show k.val < 64 by omega) z_
    split
    · rename_i none_
      have off := off.mp none_
      refine Gives.step fun s s_ => ?_
      have s_ := got s s_
      rw [m.ahead k.val le_rfl,at_k] at s_
      obtain rfl := Option.some.inj s_
      obtain ⟨start,run,start_⟩ := index_ o.val[k.val]
      obtain ⟨e,run',e_⟩ := end_is o1 k (Slice.len b1) (by scalar_tac)
      have e_ : e.val = stop o.val b.val.length k.val := by
        rw [e_]; unfold stop; rw [m.ahead (k.val+1) (by omega)]; simp [m.size]
      simp only [run,run',bind_ok,bind_tc_ok]
      refine Gives.step fun b2 b2_ => Gives.step fun p p_ => Gives.step fun o2 o2_ => ?_
      obtain ⟨ordered,top⟩ := laid _ _ at_k
      rw [← start_,← e_] at ordered
      rw [← e_] at top
      have below := m.below
      rw [low_,← start_] at below
      have b2_ : b2.val = b1.val.take w.val ++ (b1.val.take e.val).drop start.val ++ b1.val.drop (w.val + (e.val - start.val)) := by
        split at b2_
        · exact copied _ _ _ _ _ b2_
        · rename_i same
          obtain rfl : start = w := UScalar.eq_of_val_eq (by simpa using same)
          obtain rfl : b1 = b2 := by simpa using b2_
          have := m.size
          rw [show start.val + (e.val - start.val) = e.val by omega]
          have : (b1.val.take e.val) = b1.val.take start.val ++ (b1.val.take e.val).drop start.val := by
            conv_lhs => rw [← List.take_append_drop start.val (b1.val.take e.val)]
            rw [List.take_take,Nat.min_eq_left ordered]
          rw [← this,List.take_append_drop]
      have p_ := packed (by omega) p p_
      obtain ⟨_,o2_⟩ := put o2 o2_
      obtain ⟨d,run,wrap,d_⟩ := Straight.minusSize e start ordered
      obtain ⟨w',run',wrap',w'_⟩ := Straight.plusSize w d (by scalar_tac)
      simp only [run,wrap,run',wrap',bind_ok,bind_tc_ok]
      refine Gives.ret ⟨rfl,by simp only [k1_]; omega,?_⟩
      have new := step_kept laid lt m (b2 := b2.val) p_ (by rw [low_,← start_,← e_]; exact b2_)
      rw [low_,← start_,← e_] at new
      dsimp only
      rw [k1_,o2_,w'_,d_]
      exact new
    · rename_i some_
      have on : bit shared k.val := by by_contra no; exact some_ (off.mpr no)
      refine Gives.ret ⟨rfl,by simp only [k1_]; omega,?_⟩
      dsimp only
      rw [k1_]
      exact step_shared laid lt m on
  · simp only [LoopRounds.noNumber k _ lt,bind_ok,bind_tc_ok]
    refine Gives.ret ?_
    rw [n_] at lt
    have all : k.val = o.val.length := by omega
    exact all ▸ m

theorem point_is {table : List Std.U8} {t : Nat → List Std.U8} (o : Slice DynStringOffset) (shared : Std.U64) (owner : Array Std.U8 64#usize)
    (skip : Array Std.U32 64#usize) (small : table.length < 2^32) (kept : ∀ i, i < o.val.length → ¬ bit shared i → Holds table o.val i (t i))
    (owned : ∀ i, bit shared i → ∃ k s, owner.val[i]? = some k ∧ skip.val[i]? = some s ∧ k.val < o.val.length ∧ ¬ bit shared k.val ∧
      s.val ≤ (t k.val).length ∧ t i = (t k.val).drop s.val) :
    Gives (suffixes.point o shared owner skip) fun r => r.val.length = o.val.length ∧ ∀ i, i < o.val.length → Holds table r.val i (t i) := by
  unfold suffixes.point suffixes.point_loop
  refine Gives.loops (inv := fun (o1,s1) => o1.val.length = o.val.length ∧ (∀ i, bit s1 i → bit shared i) ∧
    ∀ i, i < o.val.length → ¬ bit s1 i → Holds table o1.val i (t i)) ?_ ⟨rfl,fun _ h => h,kept⟩
  intro ⟨o1,s1⟩ ⟨count,part,has⟩
  unfold suffixes.point_loop.body
  by_cases zero : s1 = 0#u64
  · subst zero
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact Gives.ret ⟨count,fun i lt => has i lt (by simp [bit])⟩
  · have nz : s1.bv ≠ 0 := fun h => zero ((UScalar.eq_equiv_bv_eq _ _).mpr h)
    have i_ := Wasm.Marks.scalarFirst s1 nz
    have picked := ((Wasm.Marks.mem _ _).mp (Wasm.Marks.picked nz))
    simp only [bne_iff_ne,ne_eq,zero,not_false_eq_true,ite_true,lift,bind_ok,bind_tc_ok]
    generalize UScalar.cast .Usize (core.num.U64.trailing_zeros s1) = i at i_ ⊢
    have on : bit s1 i.val := by rw [i_]; exact picked.2
    obtain ⟨k,s,own,from_,inside,free,room,eq⟩ := owned _ (part _ on)
    obtain ⟨p,p_,held⟩ := has k.val inside fun h => free (part _ h)
    refine Gives.step fun k' k'_ => ?_
    obtain rfl : k = k' := by have := got' k' k'_; rw [own] at this; exact Option.some.inj this
    have kk : (UScalar.cast .Usize k : Std.Usize).val = k.val := by simp
    refine Gives.step fun p' p'_ => ?_
    obtain rfl : p = p' := by have := got p' p'_; rw [kk,p_] at this; exact Option.some.inj this
    obtain ⟨start,run,start_⟩ := index_ p
    simp only [run,bind_ok,bind_tc_ok]
    refine Gives.step fun s' s'_ => ?_
    obtain rfl : s = s' := by have := got' s' s'_; rw [from_] at this; exact Option.some.inj this
    have ss : (UScalar.cast .Usize s : Std.Usize).val = s.val := by simp
    have fits : at_ p + s.val < 2^32 := by
      have := held.length_le
      have : at_ p < 2^32 := UScalar.hBounds (show Std.U32 from p)
      simp only [List.length_drop] at *
      omega
    obtain ⟨q,run,wrap,q_⟩ := Straight.plusSize start (UScalar.cast .Usize s) (by rw [ss,start_]; scalar_tac)
    rw [ss,start_] at q_
    obtain ⟨s2,run',wrap',s2_⟩ := Straight.minus64 s1 1#u64 (by
      have : s1.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp; omega)
    simp only [run,wrap,run',wrap',bind_ok,bind_tc_ok]
    refine Gives.step fun new new_ => Gives.step fun o2 o2_ => Gives.ret ?_
    have new_ := packed (by omega) new new_
    obtain ⟨i_in,o2_⟩ := put o2 o2_
    have clear_ : (s1 &&& s2).bv = Wasm.Marks.clear s1.bv := by
      have : s2.bv = @HSub.hSub (BitVec 64) (BitVec 64) (BitVec 64) _ s1.bv 1 := by
        apply BitVec.eq_of_toNat_eq
        have le : (1 : BitVec 64) ≤ s1.bv := by
          rw [BitVec.le_def]
          have : s1.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
          show 1 ≤ s1.val
          omega
        rw [BitVec.toNat_sub_of_le le]
        exact s2_
      show @HAnd.hAnd (BitVec 64) (BitVec 64) (BitVec 64) _ s1.bv s2.bv = _
      rw [this]; rfl
    have bits : ∀ j, bit (s1 &&& s2) j ↔ bit s1 j ∧ i.val < j := by
      intro j
      by_cases big : 64 ≤ j
      · simp [bit,BitVec.getLsbD_of_ge _ _ big]
      · have := Wasm.Marks.remaining nz j
        simp only [Wasm.Marks.mem,← clear_,← i_] at this
        have lt : j < 64 := by omega
        simpa [bit,lt] using this
    refine ⟨by rw [o2_]; simp [count],fun j h => part j ((bits j).mp h).1,fun j lt off => ?_⟩
    by_cases same : j = i.val
    · subst same
      refine ⟨new,by rw [o2_]; exact List.getElem?_set_self i_in,?_⟩
      rw [new_,q_,eq,← List.drop_drop]
      obtain ⟨rest,rest_⟩ := held
      rw [← rest_,List.drop_append_of_le_length room]
      exact List.prefix_append _ _
    · have : ¬ bit s1 j := by
        intro on
        have : ¬ i.val < j := fun h => off ((bits j).mpr ⟨on,h⟩)
        have := Wasm.Marks.before (w := s1.bv) (i := j) on
        omega
      obtain ⟨q',q'_,h⟩ := has j lt this
      exact ⟨q',by rw [o2_,List.getElem?_set_ne (Ne.symm same)]; exact q'_,h⟩

/-- After names have been joined, each offset still leads to its own name, and the bytes before the names are the same. -/
theorem compacted (bytes : alloc.vec.Vec Std.U8) (offsets : Slice DynStringOffset) (order : Slice Std.U8) (few : offsets.val.length ≤ 64)
    (small : bytes.val.length < 2^32) (once : order.val.Nodup) (laid : Laid offsets.val bytes.val.length) :
    Gives (suffixes.compact_ordered bytes offsets order) fun r => r.1.val.length ≤ bytes.val.length ∧ r.2.val.length = offsets.val.length ∧
      (∀ first, offsets.val[0]? = some first → r.1.val.take (at_ first) = bytes.val.take (at_ first)) ∧
      ∀ i, i < offsets.val.length → Holds r.1.val r.2.val i (text bytes.val offsets.val i) := by
  unfold suffixes.compact_ordered
  refine Gives.step fun ⟨shared,owner,skip⟩ made => ?_
  have same : (alloc.vec.Vec.deref bytes).val = bytes.val := Slice.from_val _ _
  have owned := share_is _ offsets order _ _ few (by rw [same]; exact small) once _ made
  rw [same] at owned
  change Gives (if shared = 0#u64 then _ else _) _
  by_cases none_ : shared = 0#u64
  · rw [ite_eq_left none_]
    refine Gives.ret ⟨le_rfl,rfl,fun _ _ => rfl,fun i lt => ⟨_,List.getElem?_eq_getElem lt,?_⟩⟩
    simp only [text,List.getElem?_eq_getElem lt,List.drop_take]
    exact List.take_prefix _ _
  · rw [ite_eq_right none_]
    simp only [lift,bind_ok,bind_tc_ok,alloc.vec.Vec.deref_mut]
    change Gives (do
      let r ← suffixes.move_survivors bytes.slice offsets shared
      let table ← alloc.vec.Vec.truncate ⟨r.2.1⟩ r.1
      let o2 ← suffixes.point r.2.2 shared owner skip
      ok (table,o2)) _
    refine Gives.step fun ⟨w,b1,o1⟩ moved => Gives.step fun table cut => ?_
    have input : bytes.slice.val = bytes.val := rfl
    obtain ⟨first,first_,m⟩ := move_is bytes.slice offsets shared few (by rw [input]; exact small) (by rw [input]; exact laid) _ moved
    dsimp only at m
    rw [input] at m
    have table_ : table.val = b1.val.take w.val := by
      unfold alloc.vec.Vec.truncate at cut
      obtain rfl := (show _ = table by simpa using cut)
      simp
      rfl
    have short : table.val.length ≤ bytes.val.length := by rw [table_,← m.size]; simp
    refine Gives.step fun o2 pointed => Gives.ret ?_
    obtain ⟨count,all⟩ := point_is (table := table.val) (t := text bytes.val offsets.val) o1 shared owner skip (by omega)
      (fun i lt off => by rw [table_]; exact m.done_ i (by rw [← m.count]; exact lt) (by rw [← m.count]; exact lt) off)
      (fun i on => by
        obtain ⟨_,k,s,a,b,c,d,e,f⟩ := owned i on
        exact ⟨k,s,a,b,by rw [m.count]; exact c,d,e,f⟩) _ pointed
    refine ⟨short,count.trans m.count,fun f f_ => ?_,fun i lt => all i (by rw [m.count]; exact lt)⟩
    obtain rfl := Option.some.inj (first_.symm.trans f_)
    dsimp only
    rw [table_,List.take_take,Nat.min_eq_left m.above]
    exact m.front

/-- An example, so that the assumptions can hold together: the names `ab` and `b`. The catalog runs it too (`JoinedNames`). -/
theorem two_names : Gives (suffixes.compact_ordered (.from [97#u8,98#u8,0#u8,98#u8,0#u8] (by simp; scalar_tac)) (.from [0#u32,3#u32] (by simp; scalar_tac))
    (.from [0#u8,1#u8] (by simp; scalar_tac))) fun r => Holds r.1.val r.2.val 0 [97#u8,98#u8,0#u8] ∧ Holds r.1.val r.2.val 1 [98#u8,0#u8] := by
  refine Gives.imp (compacted _ _ _ (by simp) (by simp) (by simp) ?_) fun r h => ⟨?_,?_⟩
  · intro i o at_i
    simp only [Slice.from_val] at at_i ⊢
    match i, at_i with
    | 0, h => obtain rfl : 0#u32 = o := by simpa using h
              simp [stop]
    | 1, h => obtain rfl : 3#u32 = o := by simpa using h
              simp [stop]
  · simpa [text,stop] using h.2.2.2 0 (by simp)
  · simpa [text,stop] using h.2.2.2 1 (by simp)

#print axioms compacted
#print axioms two_names
end CompactNames
