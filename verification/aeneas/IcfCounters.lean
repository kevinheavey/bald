import Straight
import IcfPrefilter

/-! Each counter saturates at two, so a repeated hash is always retained,
and one whose two counters are not both shared is dropped. -/
open Aeneas Aeneas.Std Result bald_icf_prefilter.duplicates
namespace IcfCounters

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Bit `p` of the packed counters. -/
def bit (l : List Std.U64) (p : Nat) : Bool := (l[p / 64]?).elim false fun w => w.bv.getLsbD (p % 64)

theorem shrU64By (x : Std.U64) (s : Std.U32) (h : s.val < 64) :
    Std.U64.wrapping_shr x s = ⟨x.bv >>> s.val⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt h))

theorem shrAny {t u} (x : UScalar t) (s : UScalar u) (h : s.val < t.numBits) :
    x >>> s = ok ⟨x.bv >>> s.val⟩ := by
  change UScalar.shiftRight x s.val = _
  simp only [UScalar.shiftRight,h,ite_true]
  rfl

theorem shlAny {t u} (x : UScalar t) (s : UScalar u) (h : s.val < t.numBits) :
    x <<< s = ok ⟨x.bv <<< s.val⟩ := by
  change UScalar.shiftLeft x s.val = _
  simp only [UScalar.shiftLeft,h,ite_true]
  rfl

theorem word_bits (w : BitVec 64) (s p : Nat) (hs : s < 63) (hp : p < 64) :
    (w ||| ((1#64 ||| (((w >>> s) &&& 1#64) <<< 1)) <<< s)).getLsbD p =
      (w.getLsbD p || decide (p = s) || (decide (p = s + 1) && w.getLsbD s)) := by
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_one,hp]
  by_cases below : p < s
  · simp [below,show p ≠ s by omega,show p ≠ s + 1 by omega]
  · by_cases same : p = s
    · subst same; simp
    · by_cases next : p = s + 1
      · subst next; simp
      · simp [below,same,next,show p - s ≠ 0 by omega,show ¬ p - s - 1 = 0 by omega]

/-- Bit `2 * i` says that counter `i` was used, and the next bit that it was used again. -/
theorem increment_run (c : Counters) (i : Std.Usize) (room : i.val < 32 * c.words.val.length) :
    ∃ d, Counters.increment c i = ok d ∧ d.mask = c.mask ∧ d.words.val.length = c.words.val.length ∧
      ∀ p, bit d.words.val p = (bit c.words.val p || decide (p = 2 * i.val) ||
        (decide (p = 2 * i.val + 1) && bit c.words.val (2 * i.val))) := by
  obtain ⟨q,div,isq⟩ : ∃ q : Std.Usize, i / 32#usize = ok q ∧ q.val = i.val / (32#usize).val :=
    UScalar.div_spec i (y := 32#usize) (by simp)
  obtain ⟨r,rem,isr⟩ : ∃ r : Std.Usize, i % 32#usize = ok r ∧ r.val = i.val % (32#usize).val :=
    Straight.result (UScalar.rem_spec i (y := 32#usize) (by simp))
  have isq' : q.val = i.val / 32 := by simpa using isq
  have isr' : r.val = i.val % 32 := by simpa using isr
  have top : i.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨s,mul,wmul,iss⟩ : ∃ s : Std.Usize, r * 2#usize = ok s ∧ Std.Usize.wrapping_mul r 2#usize = s ∧
      s.val = r.val * (2#usize).val := Straight.timesSize r 2#usize (by change r.val * 2 ≤ _; scalar_tac)
  have iss' : s.val = r.val * 2 := iss
  obtain ⟨w,at_⟩ : ∃ w, c.words.val[q.val]? = some w := ⟨_,List.getElem?_eq_getElem (h := by omega)⟩
  have small : s.val < 64 := by omega
  have cast32 : (UScalar.cast .U32 s).val = s.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change s.val < 2 ^ 32; omega)
  have small32 : (UScalar.cast .U32 s).val < 64 := by rw [cast32]; exact small
  have right : ∀ x : Std.U64, x >>> s = ok ⟨x.bv >>> s.val⟩ := fun x => shrAny x s small
  have left : ∀ x : Std.U64, x <<< s = ok ⟨x.bv <<< s.val⟩ := fun x => shlAny x s small
  have wright : ∀ x : Std.U64, Std.U64.wrapping_shr x (UScalar.cast .U32 s) = ⟨x.bv >>> s.val⟩ := by
    intro x; rw [shrU64By x _ small32,cast32]
  have wleft : ∀ x : Std.U64, Std.U64.wrapping_shl x (UScalar.cast .U32 s) = ⟨x.bv <<< s.val⟩ := by
    intro x; rw [Straight.shlU64By x _ small32,cast32]
  have one : ∀ x : Std.U64, x <<< 1#i32 = ok ⟨x.bv <<< 1⟩ := fun x => Straight.shl x 1#i32 (by decide)
  have wone : ∀ x : Std.U64, Std.U64.wrapping_shl x (IScalar.hcast .U32 1#i32) = ⟨x.bv <<< 1⟩ :=
    fun x => Straight.shlU64 x 1#i32 (by decide)
  have seek : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) c.words q =
      ok (w,fun x => c.words.set q x) := by
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec c.words q (by scalar_tac))
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine run.trans ?_
    rw [show c.words.val[q.val] = w from (List.getElem?_eq_some_iff.mp at_).2]
  let b : Std.U64 := ⟨w.bv ||| ((1#64 ||| (((w.bv >>> s.val) &&& 1#64) <<< 1)) <<< s.val)⟩
  have total : Counters.increment c i = ok {c with words := c.words.set q b} := by
    simp only [Counters.increment,div,rem,mul,wmul,seek,bind_tc_ok,lift,right,left,wright,wleft,one,wone]
    simp only [bind_ok,mul,wmul,left,right,wleft,wright,one,wone,seek]
    rfl
  refine ⟨_,total,rfl,by simp,fun p => ?_⟩
  have entry : bit c.words.val (2 * i.val) = w.bv.getLsbD s.val := by
    have a : 2 * i.val / 64 = q.val := by omega
    have e : 2 * i.val % 64 = s.val := by omega
    simp [bit,a,e,at_]
  rw [entry]
  by_cases here : p / 64 = q.val
  · have old : bit c.words.val p = w.bv.getLsbD (p % 64) := by simp [bit,here,at_]
    have new : bit (c.words.set q b).val p = b.bv.getLsbD (p % 64) := by
      simp [bit,here,List.getElem?_set,show q.val < c.words.val.length by omega]
    rw [old,new,word_bits w.bv s.val (p % 64) (by omega) (by omega)]
    have a : (p % 64 = s.val) = (p = 2 * i.val) := by apply propext; omega
    have e : (p % 64 = s.val + 1) = (p = 2 * i.val + 1) := by apply propext; omega
    simp only [a,e]
  · have new : bit (c.words.set q b).val p = bit c.words.val p := by
      simp [bit,List.getElem?_set,Ne.symm here]
    rw [new]
    simp [show p ≠ 2 * i.val by omega,show p ≠ 2 * i.val + 1 by omega]

/-- The two counters that a hash uses. -/
def low (mask : Std.Usize) (h : Std.U64) : Nat := (h.val % 2 ^ System.Platform.numBits) &&& mask.val
def high (mask : Std.Usize) (h : Std.U64) : Nat := ((h.val / 2 ^ 32) &&& mask.val) + mask.val + 1

/-- There are two tables of `mask + 1` counters. -/
def Shape (c : Counters) : Prop :=
  2 * (c.mask.val + 1) = 32 * c.words.val.length ∧ 32 * c.words.val.length ≤ Std.Usize.max

theorem slots (c : Counters) (shape : Shape c) (h : Std.U64) :
    ∃ a b x : Std.Usize, UScalar.cast .Usize h &&& c.mask = a ∧ a.val = low c.mask h ∧
      UScalar.cast .Usize (⟨h.bv >>> 32⟩ : Std.U64) &&& c.mask = b ∧
      b + c.mask = ok x ∧ Std.Usize.wrapping_add b c.mask = x ∧
      ∃ y : Std.Usize, x + 1#usize = ok y ∧ Std.Usize.wrapping_add x 1#usize = y ∧ y.val = high c.mask h ∧
      a.val < 32 * c.words.val.length ∧ y.val < 32 * c.words.val.length ∧ a.val < y.val := by
  obtain ⟨even,room⟩ := shape
  have la : (UScalar.cast .Usize h &&& c.mask).val = low c.mask h := by
    simp [low,UScalar.cast_val_eq]
  have top : h.val / 2 ^ 32 < 2 ^ System.Platform.numBits := by
    have := h.hBounds
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> scalar_tac
  have lb : (UScalar.cast .Usize (⟨h.bv >>> 32⟩ : Std.U64) &&& c.mask).val = (h.val / 2 ^ 32) &&& c.mask.val := by
    rw [UScalar.val_and,UScalar.cast_val_eq]
    have e : (⟨h.bv >>> 32⟩ : Std.U64).val = h.val / 2 ^ 32 := by
      change (h.bv >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    rw [e]
    exact congrArg (· &&& c.mask.val) (Nat.mod_eq_of_lt top)
  have ba : low c.mask h ≤ c.mask.val := Nat.and_le_right
  have bb : (h.val / 2 ^ 32) &&& c.mask.val ≤ c.mask.val := Nat.and_le_right
  obtain ⟨x,addx,waddx,vx⟩ := Straight.plusSize (UScalar.cast .Usize (⟨h.bv >>> 32⟩ : Std.U64) &&& c.mask) c.mask
    (by rw [lb]; omega)
  rw [lb] at vx
  obtain ⟨y,addy,waddy,vy⟩ := Straight.plusSize x 1#usize (by rw [vx]; change _ + 1 ≤ _; omega)
  have vy' : y.val = x.val + 1 := vy
  refine ⟨_,_,x,rfl,la,rfl,addx,waddx,y,addy,waddy,?_,?_,?_,?_⟩
  · rw [vy',vx]; rfl
  · rw [la]; omega
  · omega
  · rw [la]; omega

theorem insert_run (c : Counters) (shape : Shape c) (h : Std.U64) :
    ∃ d, Counters.insert c h = ok d ∧ d.mask = c.mask ∧ Shape d ∧
      ∀ p, bit d.words.val p = (bit c.words.val p || decide (p = 2 * low c.mask h) || decide (p = 2 * high c.mask h) ||
        (decide (p = 2 * low c.mask h + 1) && bit c.words.val (2 * low c.mask h)) ||
        (decide (p = 2 * high c.mask h + 1) && bit c.words.val (2 * high c.mask h))) := by
  obtain ⟨a,b,x,ea,va,eb,addx,waddx,y,addy,waddy,vy,ra,ry,apart⟩ := slots c shape h
  obtain ⟨d,run1,mask1,len1,bits1⟩ := increment_run c a ra
  obtain ⟨e,run2,mask2,len2,bits2⟩ := increment_run d y (by rw [len1]; exact ry)
  have right : h >>> 32#i32 = ok (⟨h.bv >>> 32⟩ : Std.U64) := Straight.shr h 32#i32 (by decide)
  have wright : Std.U64.wrapping_shr h (IScalar.hcast .U32 32#i32) = ⟨h.bv >>> 32⟩ :=
    Straight.shrU64 h 32#i32 (by decide)
  refine ⟨e,?_,mask2.trans mask1,?_,fun p => ?_⟩
  · simp only [Counters.insert,lift,bind_ok,ea,run1,right,wright,mask1,eb,addx,waddx,addy,waddy,run2]
  · unfold Shape; rw [mask2,mask1,len2,len1]; exact shape
  · rw [bits2,bits1 p,bits1 (2 * y.val),← va,← vy]
    have n1 : 2 * y.val ≠ 2 * a.val := by omega
    have n2 : 2 * y.val ≠ 2 * a.val + 1 := by omega
    simp only [n1,n2,decide_false,Bool.false_and,Bool.or_false]
    cases bit c.words.val p <;> cases bit c.words.val (2 * a.val) <;> cases bit c.words.val (2 * y.val) <;>
      by_cases h1 : p = 2 * a.val <;> by_cases h2 : p = 2 * y.val <;> by_cases h3 : p = 2 * a.val + 1 <;>
      by_cases h4 : p = 2 * y.val + 1 <;> simp [h1,h2,h3,h4]

/-- How many of the hashes use counter `i`. -/
def uses (mask : Std.Usize) (hs : List Std.U64) (i : Nat) : Nat :=
  hs.countP fun h => decide (low mask h = i) || decide (high mask h = i)

def Holds (c : Counters) (hs : List Std.U64) : Prop :=
  Shape c ∧ ∀ i, bit c.words.val (2 * i) = decide (1 ≤ uses c.mask hs i) ∧
    bit c.words.val (2 * i + 1) = decide (2 ≤ uses c.mask hs i)

theorem low_high (mask : Std.Usize) (g h : Std.U64) : low mask g < high mask h := by
  have : low mask g ≤ mask.val := Nat.and_le_right
  unfold high; omega

theorem uses_cons (mask : Std.Usize) (h : Std.U64) (hs : List Std.U64) (i : Nat) :
    uses mask (h :: hs) i = uses mask hs i + if low mask h = i ∨ high mask h = i then 1 else 0 := by
  simp [uses,List.countP_cons]

/-- Every counter holds the number of its hashes, stopping at two. -/
theorem insert_holds (c : Counters) (hs : List Std.U64) (held : Holds c hs) (h : Std.U64) :
    ∃ d, Counters.insert c h = ok d ∧ d.mask = c.mask ∧ Holds d (h :: hs) := by
  obtain ⟨shape,state⟩ := held
  obtain ⟨d,run,mask,shaped,bits⟩ := insert_run c shape h
  have apart := low_high c.mask h h
  refine ⟨d,run,mask,shaped,fun i => ?_⟩
  obtain ⟨one,two⟩ := state i
  have a := (state (low c.mask h)).1
  have b := (state (high c.mask h)).1
  simp only [bits,one,two,a,b,mask,uses_cons]
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] <;>
    by_cases h1 : low c.mask h = i <;> by_cases h2 : high c.mask h = i <;>
    simp only [h1,h2,eq_self,true_or,or_true,or_self,false_or,or_false,true_and,true_iff,ite_true,ite_false] <;> omega

theorem mask_bit (w : BitVec 64) (s : Nat) (h : s < 63) :
    (w &&& (2#64 <<< s) != 0#64) = w.getLsbD (s + 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne]
  have shape : ∀ i < 64, (w &&& (2#64 <<< s)).getLsbD i = (w.getLsbD i && decide (i = s + 1)) := by
    intro i hi
    have two : ∀ k, (2#64).getLsbD k = decide (k = 1) := by
      intro k
      rw [show (2#64) = BitVec.twoPow 64 1 from rfl,BitVec.getLsbD_twoPow]
      simp [eq_comm]
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,two,hi]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp; omega
  constructor
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [shape i hi]
    by_cases e : i = s + 1
    · subst e; simp at no; simp [no]
    · simp [e]
  · intro yes zero
    have := shape (s + 1) (by omega)
    rw [zero,yes] at this
    simp at this

open Counters.repeated.closure.Insts in
theorem query (c : Counters) (i : Std.Usize) (room : i.val < 32 * c.words.val.length) :
    CoreOpsFunctionFnMutTupleUsizeBool.call_mut c i = ok (bit c.words.val (2 * i.val + 1),c) := by
  obtain ⟨q,div,isq⟩ : ∃ q : Std.Usize, i / 32#usize = ok q ∧ q.val = i.val / (32#usize).val :=
    UScalar.div_spec i (y := 32#usize) (by simp)
  obtain ⟨r,rem,isr⟩ : ∃ r : Std.Usize, i % 32#usize = ok r ∧ r.val = i.val % (32#usize).val :=
    Straight.result (UScalar.rem_spec i (y := 32#usize) (by simp))
  have isq' : q.val = i.val / 32 := by simpa using isq
  have isr' : r.val = i.val % 32 := by simpa using isr
  have top : i.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨s,mul,wmul,iss⟩ : ∃ s : Std.Usize, r * 2#usize = ok s ∧ Std.Usize.wrapping_mul r 2#usize = s ∧
      s.val = r.val * (2#usize).val := Straight.timesSize r 2#usize (by change r.val * 2 ≤ _; scalar_tac)
  have iss' : s.val = r.val * 2 := iss
  obtain ⟨w,at_⟩ : ∃ w, c.words.val[q.val]? = some w := ⟨_,List.getElem?_eq_getElem (h := by omega)⟩
  have small : s.val < 64 := by omega
  have cast32 : (UScalar.cast .U32 s).val = s.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change s.val < 2 ^ 32; omega)
  have left : (2#u64) <<< s = ok (⟨2#64 <<< s.val⟩ : Std.U64) := shlAny 2#u64 s small
  have wleft : Std.U64.wrapping_shl 2#u64 (UScalar.cast .U32 s) = ⟨2#64 <<< s.val⟩ := by
    rw [Straight.shlU64By _ _ (by rw [cast32]; exact small),cast32]; rfl
  have seek : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) c.words q = ok w := by
    simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,at_]
  have value : (w &&& (⟨2#64 <<< s.val⟩ : Std.U64) != 0#u64) = bit c.words.val (2 * i.val + 1) := by
    have a : (2 * i.val + 1) / 64 = q.val := by omega
    have e : (2 * i.val + 1) % 64 = s.val + 1 := by omega
    have read : bit c.words.val (2 * i.val + 1) = w.bv.getLsbD (s.val + 1) := by simp [bit,a,e,at_]
    rw [read,← mask_bit w.bv s.val (by omega)]
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv_bv_eq]
    rfl
  simp only [CoreOpsFunctionFnMutTupleUsizeBool.call_mut,div,rem,lift,bind_ok]
  simp only [bind_ok,seek,mul,wmul,left,wleft,value]

theorem repeated_run (c : Counters) (shape : Shape c) (h : Std.U64) : Counters.repeated c h =
    ok (bit c.words.val (2 * low c.mask h + 1) && bit c.words.val (2 * high c.mask h + 1)) := by
  obtain ⟨a,b,x,ea,va,eb,addx,waddx,y,addy,waddy,vy,ra,ry,apart⟩ := slots c shape h
  have right : h >>> 32#i32 = ok (⟨h.bv >>> 32⟩ : Std.U64) := Straight.shr h 32#i32 (by decide)
  have wright : Std.U64.wrapping_shr h (IScalar.hcast .U32 32#i32) = ⟨h.bv >>> 32⟩ :=
    Straight.shrU64 h 32#i32 (by decide)
  have qa := query c a ra
  have qy := query c y ry
  rw [va] at qa
  rw [vy] at qy
  simp only [Counters.repeated,lift,bind_ok,ea,right,wright,eb,addx,waddx,addy,waddy]
  obtain ⟨j,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofArray 2#usize [a,y]).find
    (core.ops.function.FnMut.negate Counters.repeated.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool) c
    (fun i => !bit c.words.val (2 * i.val + 1)) (by
      intro i mem
      have room : i.val < 32 * c.words.val.length := by
        rcases List.mem_cons.mp mem with e | mem
        · rw [e]; exact ra
        · rw [List.mem_singleton.mp mem]; exact ry
      simp [core.ops.function.FnMut.negate,query c i room])
  have made : core.array.iter.IntoIter.into_iter (Array.make 2#usize [a,y]) = ok ⟨[a,y]⟩ := rfl
  simp only [made,bind_ok,core.iter.traits.iterator.Iterator.all.default,run]
  rw [← va,← vy]
  cases one : bit c.words.val (2 * a.val + 1) <;> cases two : bit c.words.val (2 * y.val + 1) <;> simp [one,two]

/-- A hash is retained exactly when both of its counters are shared. -/
theorem repeated_holds (c : Counters) (hs : List Std.U64) (held : Holds c hs) (h : Std.U64) :
    Counters.repeated c h =
      ok (decide (2 ≤ uses c.mask hs (low c.mask h)) && decide (2 ≤ uses c.mask hs (high c.mask h))) := by
  rw [repeated_run c held.1 h,(held.2 _).2,(held.2 _).2]

/-- Collisions can only retain extra hashes: one that was inserted twice always stays. -/
theorem keeps (c : Counters) (hs : List Std.U64) (held : Holds c hs) (h : Std.U64) (twice : 2 ≤ hs.count h) :
    Counters.repeated c h = ok true := by
  rw [repeated_holds c hs held h]
  have a : hs.count h ≤ uses c.mask hs (low c.mask h) :=
    List.countP_mono_left (by intro g _ e; simp at e; simp [e])
  have b : hs.count h ≤ uses c.mask hs (high c.mask h) :=
    List.countP_mono_left (by intro g _ e; simp at e; simp [e])
  have a' := twice.trans a
  have b' := twice.trans b
  simp [a',b']

theorem power (n : Nat) : ∃ k, UScalar.ceilPow2 n = 2 ^ k := by
  unfold UScalar.ceilPow2
  split
  · exact ⟨0,rfl⟩
  · exact ⟨_,rfl⟩

theorem whole (n : Nat) : 32 ∣ max (UScalar.ceilPow2 n) 32 := by
  obtain ⟨k,e⟩ := power n
  rw [e]
  by_cases small : k ≤ 5
  · have : 2 ^ k ≤ 32 := Nat.pow_le_pow_right (n := 2) (by decide) small
    rw [Nat.max_eq_right this]
  · have : 32 ∣ 2 ^ k := Nat.pow_dvd_pow (m := 5) 2 (by omega)
    rw [Nat.max_eq_left (Nat.le_of_dvd (Nat.pow_pos (by decide)) this)]
    exact this

/-- `new` starts every counter at zero. -/
theorem new_run (n : Std.Usize) (c : Counters) (run : Counters.new n = ok (some c)) :
    Holds c [] ∧ c.mask.val + 1 = max (UScalar.ceilPow2 (8 * n.val)) 32 := by
  unfold Counters.new at run
  have first := Usize.checked_mul_bv_spec n 8#usize
  cases e1 : Usize.checked_mul n 8#usize with
  | none => simp [e1,lift] at run
  | some a =>
    rw [e1] at first
    have va : a.val = 8 * n.val := by have := first.2.1; change a.val = n.val * 8 at this; omega
    simp only [e1,lift,bind_ok,core.option.Try.branch] at run
    cases e2 : core.num.Usize.checked_next_power_of_two a with
    | none => simp [e2] at run
    | some b =>
      have vb : b.val = UScalar.ceilPow2 (8 * n.val) := by
        have h := UScalar.tryMkOpt_eq .Usize (UScalar.ceilPow2 a.val)
        have e : UScalar.tryMkOpt .Usize (UScalar.ceilPow2 a.val) = some b := e2
        rw [e,va] at h
        exact h.1
      have width := whole (8 * n.val)
      rw [← vb] at width ⊢
      simp only [e2,bind_ok] at run
      obtain ⟨m,em,vm⟩ : ∃ m : Std.Usize, core.cmp.impls.OrdUsize.max b 32#usize = m ∧ m.val = max b.val 32 :=
        ⟨_,rfl,by simp [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac⟩
      rw [← vm] at width ⊢
      have wide : 32 ≤ m.val := by rw [vm]; exact Nat.le_max_right _ _
      have second := Usize.checked_mul_bv_spec m 2#usize
      cases e3 : Usize.checked_mul m 2#usize with
      | none => simp [em,e3] at run
      | some t =>
        rw [e3] at second
        have vt : t.val = 2 * m.val := by have := second.2.1; change t.val = m.val * 2 at this; omega
        obtain ⟨q,div,vq⟩ : ∃ q : Std.Usize, t / 32#usize = ok q ∧ q.val = t.val / (32#usize).val :=
          UScalar.div_spec t (y := 32#usize) (by simp)
        have vq' : q.val = t.val / 32 := vq
        obtain ⟨v,make,vv,_⟩ := Straight.result
          (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 q rfl)
        obtain ⟨k,sub,wsub,vk⟩ := Straight.minusSize m 1#usize (by change 1 ≤ m.val; omega)
        have vk' : k.val = m.val - 1 := vk
        simp only [em,e3,bind_ok,div,make,sub,wsub,ok.injEq,Option.some.injEq] at run
        subst run
        have len : v.val.length = q.val := by rw [vv]; simp
        have clear : ∀ p, bit v.val p = false := by
          intro p
          simp only [bit,vv,List.getElem?_replicate]
          split <;> simp
        refine ⟨⟨⟨?_,?_⟩,fun i => ?_⟩,?_⟩
        · simp only [len]; omega
        · simp only [len]; scalar_tac
        · simp [clear,uses]
        · simp only; omega

/-- After any run of insertions, a query answers whether both counters are shared. -/
theorem counted (n : Std.Usize) (c : Counters) (run : Counters.new n = ok (some c)) (hs : List Std.U64) :
    ∃ d, hs.foldlM Counters.insert c = ok d ∧ d.mask = c.mask ∧ Holds d hs.reverse := by
  have start := (new_run n c run).1
  suffices all : ∀ (hs seen : List Std.U64) (c : Counters), Holds c seen →
      ∃ d, hs.foldlM Counters.insert c = ok d ∧ d.mask = c.mask ∧ Holds d (hs.reverse ++ seen) by
    simpa using all hs [] c start
  intro hs
  induction hs with
  | nil => intro seen c held; exact ⟨c,rfl,rfl,held⟩
  | cons h hs ih =>
    intro seen c held
    obtain ⟨d,step,mask,next⟩ := insert_holds c seen held h
    obtain ⟨e,rest,same,done_⟩ := ih (h :: seen) d next
    refine ⟨e,?_,same.trans mask,by simpa using done_⟩
    rw [List.foldlM_cons]
    exact (Straight.pass step _).trans rest

#print axioms counted
#print axioms repeated_holds
#print axioms keeps
#print axioms new_run

end IcfCounters
