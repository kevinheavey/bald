import IcfRefine
import LoopRounds
import Straight

/-! Code folding compares where relocations point. A target is packed into two words, or kept in a pool if it does not fit, and
two functions may only be folded if their packed targets mean the same. The words must therefore keep every field, and equal
targets must compare equal wherever they are kept. -/
open Aeneas Aeneas.Std Result
open bald_icf_refine
open bald_icf_types (Target CandidateId)
open bald_icf_types.target_record
namespace TargetRecords
set_option maxHeartbeats 1000000
-- Each overflow mode leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bits as numbers -/

private theorem shl_nat (x : BitVec 64) (k : Nat) : (x <<< k).toNat = x.toNat * 2^k % 2^64 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

private theorem or_low (x t : BitVec 64) (k : Nat) (hk : k ≤ 64) (h : t.toNat < 2^k) :
    (x <<< k ||| t).toNat = x.toNat * 2^k % 2^64 + t.toNat := by
  have cut : x.toNat * 2^k % 2^64 = (x.toNat % 2^(64-k)) <<< k := by
    rw [Nat.shiftLeft_eq]
    conv => lhs; rw [show 2^64 = 2^(64-k) * 2^k by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_mod_mul_right _ _ _
  rw [BitVec.toNat_or,shl_nat,cut]
  exact (Nat.shiftLeft_add_eq_or_of_lt h _).symm

private theorem and_low (x : BitVec 64) (k : Nat) (m : BitVec 64) (hm : m.toNat = 2^k - 1) : (x &&& m).toNat = x.toNat % 2^k := by
  rw [BitVec.toNat_and,hm,Nat.and_two_pow_sub_one_eq_mod]

private theorem shr_nat (x : BitVec 64) (k : Nat) : (x >>> k).toNat = x.toNat / 2^k := by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

private theorem sar_nat (x : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    (x.sshiftRight k).toNat = if x.toNat < 2^63 then x.toNat / 2^k else x.toNat / 2^k + 2^64 - 2^(64-k) := by
  have top := x.isLt
  have pos := Nat.two_pow_pos k
  have whole : 2^(64-k) * 2^k = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
  have low : x.toNat / 2^k < 2^(64-k) := by
    rw [Nat.div_lt_iff_lt_mul pos,whole]; exact top
  have most : 2^(64-k) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases h : x.toNat < 2^63
  · have clear : x.msb = false := by rw [BitVec.msb_eq_decide]; simpa using h
    rw [ite_eq_left h,BitVec.sshiftRight_eq_of_msb_false clear,shr_nat]
  · have set_ : x.msb = true := by rw [BitVec.msb_eq_decide]; simpa using h
    have turn : (2^64 - (x.toNat + 1)) / 2^k = 2^(64-k) - (x.toNat / 2^k + 1) := by
      rw [← whole,Nat.mul_comm (2^(64-k))]; exact Nat.mul_sub_div _ _ _ (by rw [Nat.mul_comm,whole]; exact top)
    rw [ite_eq_right h,BitVec.sshiftRight_eq_of_msb_true set_,BitVec.toNat_not,shr_nat,BitVec.toNat_not,
      show 2^64 - 1 - x.toNat = 2^64 - (x.toNat + 1) by omega,turn]
    omega

/-- What a signed field of `b` bits holds: small numbers and the two's complement of small negative ones. -/
def signed (b v : Nat) : Bool := v < 2^(b-1) || 2^64 - 2^(b-1) ≤ v

private theorem within (v : Std.U64) (limit lower : Std.I64) (low : lower.val = -limit.val) {b : Nat}
    (is : limit.val = 2^(b-1)) (small : b ≤ 63) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 ⟨lower,limit⟩
      (UScalar.hcast .I64 v) = ok (signed b v.val) := by
  have top : v.val < 2^64 := v.bv.isLt
  have value : (UScalar.hcast .I64 v : Std.I64).val = if v.val < 2^63 then (v.val : Int) else v.val - 2^64 := by
    show (v.bv.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]
    show (if 2 * v.val < _ then _ else _) = _
    split <;> split <;> first | rfl | omega
  have half : (2:Nat)^(b-1) ≤ 2^62 := Nat.pow_le_pow_right (by decide) (by omega)
  have cast : limit.val = ((2^(b-1) : Nat) : Int) := by rw [is]; simp
  have less : liftFun2 core.cmp.impls.PartialOrdI64.lt (UScalar.hcast .I64 v) limit =
      ok (decide ((UScalar.hcast .I64 v : Std.I64).val < limit.val)) := rfl
  simp only [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,bind_ok,less,low,value,cast,signed]
  generalize 2^(b-1) = l at half
  by_cases neg : v.val < 2^63
  · rw [ite_eq_left neg,decide_eq_true (show -(l:Int) ≤ (v.val : Int) by omega)]
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    rw [decide_eq_false (show ¬ 2^64 - l ≤ v.val by omega),Bool.or_false]
    congr 1; exact decide_eq_decide.mpr (by omega)
  · rw [ite_eq_right neg]
    by_cases near : 2^64 - l ≤ v.val
    · rw [decide_eq_true (show -(l:Int) ≤ (v.val : Int) - 2^64 by omega),decide_eq_true near,Bool.or_true,
        decide_eq_true (show (v.val : Int) - 2^64 < (l:Int) by omega)]
      rfl
    · rw [decide_eq_false (show ¬ -(l:Int) ≤ (v.val : Int) - 2^64 by omega),decide_eq_false near,
        decide_eq_false (show ¬ v.val < l by omega)]
      rfl

private theorem payload60 (v : Std.U64) : ∃ o, signed_payload 60#u32 v = ok o ∧
    if signed 60 v.val then ∃ p : Std.U64, o = some p ∧ p.val = v.val % 2^60 else o = none := by
  have one : (60#u32 : Std.U32) - 1#u32 = ok 59#u32 := by rfl
  have one' : Std.U32.wrapping_sub 60#u32 1#u32 = 59#u32 := by rfl
  have lim : (1#i64 : Std.I64) <<< 59#u32 = ok 576460752303423488#i64 := by rfl
  have lim' : Std.I64.wrapping_shl 1#i64 59#u32 = 576460752303423488#i64 := by rfl
  have neg : (-. (576460752303423488#i64 : Std.I64)) = ok (Std.I64.wrapping_neg 576460752303423488#i64) := by rfl
  have low : (Std.I64.wrapping_neg 576460752303423488#i64).val = -576460752303423488 := by rfl
  have two : (1#u64 : Std.U64) <<< 60#u32 = ok 1152921504606846976#u64 := by rfl
  have two' : Std.U64.wrapping_shl 1#u64 60#u32 = 1152921504606846976#u64 := by rfl
  have mask : (1152921504606846976#u64 : Std.U64) - 1#u64 = ok 1152921504606846975#u64 := by rfl
  have mask' : Std.U64.wrapping_sub 1152921504606846976#u64 1#u64 = 1152921504606846975#u64 := by rfl
  unfold signed_payload
  simp only [one,one',lim,lim',neg,two,two',mask,mask',lift,bind_ok,within v 576460752303423488#i64 _ low (b := 60) (by rfl) (by decide),core.bool.Bool.then_some]
  refine ⟨_,rfl,?_⟩
  by_cases h : signed 60 v.val = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨_,rfl,and_low v.bv 60 _ rfl⟩
  · rw [ite_eq_right h,ite_eq_right h]

private theorem payload28 (v : Std.U64) : ∃ o, signed_payload 28#u32 v = ok o ∧
    if signed 28 v.val then ∃ p : Std.U64, o = some p ∧ p.val = v.val % 2^28 else o = none := by
  have one : (28#u32 : Std.U32) - 1#u32 = ok 27#u32 := by rfl
  have one' : Std.U32.wrapping_sub 28#u32 1#u32 = 27#u32 := by rfl
  have lim : (1#i64 : Std.I64) <<< 27#u32 = ok 134217728#i64 := by rfl
  have lim' : Std.I64.wrapping_shl 1#i64 27#u32 = 134217728#i64 := by rfl
  have neg : (-. (134217728#i64 : Std.I64)) = ok (Std.I64.wrapping_neg 134217728#i64) := by rfl
  have low : (Std.I64.wrapping_neg 134217728#i64).val = -134217728 := by rfl
  have two : (1#u64 : Std.U64) <<< 28#u32 = ok 268435456#u64 := by rfl
  have two' : Std.U64.wrapping_shl 1#u64 28#u32 = 268435456#u64 := by rfl
  have mask : (268435456#u64 : Std.U64) - 1#u64 = ok 268435455#u64 := by rfl
  have mask' : Std.U64.wrapping_sub 268435456#u64 1#u64 = 268435455#u64 := by rfl
  unfold signed_payload
  simp only [one,one',lim,lim',neg,two,two',mask,mask',lift,bind_ok,within v 134217728#i64 _ low (b := 28) (by rfl) (by decide),core.bool.Bool.then_some]
  refine ⟨_,rfl,?_⟩
  by_cases h : signed 28 v.val = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨_,rfl,and_low v.bv 28 _ rfl⟩
  · rw [ite_eq_right h,ite_eq_right h]

/-! # Shifts -/

private theorem left (x : Std.U64) (s : Std.I32) (k : Nat) (h : 0 ≤ s.val ∧ s.toNat < 64) (is : s.toNat = k) : ∃ y : Std.U64,
    x <<< s = ok y ∧ Std.U64.wrapping_shl x (IScalar.hcast .U32 s) = y ∧ y.bv = x.bv <<< k := by
  subst is; exact ⟨⟨x.bv <<< s.toNat⟩,Straight.shl x s h,Straight.shlU64 x s h,rfl⟩

private theorem right (x : Std.U64) (s : Std.I32) (k : Nat) (h : 0 ≤ s.val ∧ s.toNat < 64) (is : s.toNat = k) : ∃ y : Std.U64,
    x >>> s = ok y ∧ Std.U64.wrapping_shr x (IScalar.hcast .U32 s) = y ∧ y.val = x.val / 2^k := by
  subst is; exact ⟨⟨x.bv >>> s.toNat⟩,Straight.shr x s h,Straight.shrU64 x s h,shr_nat _ _⟩

private theorem arith (x : Std.U64) (s : Std.I32) (k : Nat) (h : 0 ≤ s.val ∧ s.toNat < 64) (is : s.toNat = k) : ∃ y : Std.I64,
    (UScalar.hcast .I64 x : Std.I64) >>> s = ok y ∧ Std.I64.wrapping_shr (UScalar.hcast .I64 x) (IScalar.hcast .U32 s) = y ∧
      (IScalar.hcast .U64 y : Std.U64).val = if x.val < 2^63 then x.val / 2^k else x.val / 2^k + 2^64 - 2^(64-k) := by
  subst is
  refine ⟨_,Straight.sar _ s h,Straight.shrI64 _ s h,?_⟩
  have := sar_nat x.bv s.toNat (by omega)
  show (((x.bv.setWidth 64).sshiftRight s.toNat).signExtend 64).toNat = _
  rw [BitVec.setWidth_eq,BitVec.signExtend_eq]
  exact this

private theorem up (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (by decide))

/-! # One target -/

/-- `starts` numbers the sections of all files in order, as `TargetContext::new` does. -/
structure Numbered (starts : List Std.U32) : Prop where
  rising : starts.Pairwise fun a b => a.val ≤ b.val

/-- Counting the sections of any files gives such numbers, or nothing if they do not fit 32 bits. -/
theorem starts_exact {T I : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (counts : T) (i : I) (cs : List Std.Usize)
    (begins : inst.into_iter counts = ok i) (yields : inst.iteratorInst.Yields i cs) (room : cs.length < Std.Usize.max) :
    ∃ o, starts inst counts = ok o ∧ ∀ v, o = some v → Numbered v.val ∧ v.val.length = cs.length + 1 := by
  suffices walk : ∀ (kept : alloc.vec.Vec Std.U32) (next : Std.U32), kept.val.length + cs.length < Std.Usize.max → Numbered kept.val →
      (∀ a ∈ kept.val, a.val ≤ next.val) → ∃ o, starts_loop inst i kept next = ok o ∧
        ∀ v, o = some v → Numbered v.val ∧ v.val.length = kept.val.length + cs.length + 1 by
    obtain ⟨o,run,is⟩ := walk (alloc.vec.Vec.new _) 0#u32 (by simpa using room) ⟨by simp⟩ (by simp)
    exact ⟨o,by unfold starts; rw [begins]; exact (Straight.pass rfl _).trans run,by simpa using is⟩
  clear begins room
  unfold starts_loop
  have grown (kept : List Std.U32) (next : Std.U32) (h : Numbered kept) (most : ∀ a ∈ kept, a.val ≤ next.val) : Numbered (kept ++ [next]) :=
    ⟨List.pairwise_append.mpr ⟨h.rising,by simp,fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact most a ha⟩⟩
  induction yields with
  | nil stop =>
    intro kept next room sorted most
    obtain ⟨w,push,isW⟩ := Straight.result (alloc.vec.Vec.push_spec kept next (by simp at room; scalar_tac))
    refine ⟨some w,LoopRounds.last (by simp [starts_loop.body,stop,push]),?_⟩
    rintro v ⟨rfl⟩
    exact ⟨by rw [isW]; exact grown _ _ sorted most,by rw [isW]; simp⟩
  | cons step rest ih =>
    rename_i s t x xs
    intro kept next room sorted most
    simp only [List.length_cons] at room ⊢
    obtain ⟨w,push,isW⟩ := Straight.result (alloc.vec.Vec.push_spec kept next (by scalar_tac))
    have stopped (out : Option (alloc.vec.Vec Std.U32)) (none_ : out = none) :
        ∀ v, out = some v → Numbered v.val ∧ v.val.length = kept.val.length + (xs.length + 1) + 1 := fun v h => by rw [none_] at h; cases h
    obtain ⟨r,convert,fine,far⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
    by_cases fits : x.val ≤ Std.U32.max
    · obtain ⟨n,rfl,isN⟩ := fine fits
      have top := Std.U32.checked_add_bv_spec next n
      cases sum : Std.U32.checked_add next n with
      | none =>
        exact ⟨none,LoopRounds.last (by simp [starts_loop.body,step,push,convert,core.result.Result.ok,core.option.Try.branch,lift,sum,
          core.option.FromResidual.from_residual]),stopped none rfl⟩
      | some y =>
        rw [sum] at top
        have isY : y.val = next.val + n.val := top.2.1
        obtain ⟨o,run,is⟩ := ih w y (by rw [isW]; simp; omega) (by rw [isW]; exact grown _ _ sorted most) (fun a ha => by
          rw [isW] at ha
          rcases List.mem_append.mp ha with ha | ha
          · have := most a ha; omega
          · rw [List.mem_singleton.mp ha]; omega)
        refine ⟨o,(LoopRounds.more ?_).trans run,fun v h => ?_⟩
        · simp [starts_loop.body,step,push,convert,core.result.Result.ok,core.option.Try.branch,lift,sum]
        · obtain ⟨a,b⟩ := is v h
          exact ⟨a,by rw [b,isW]; simp; omega⟩
    · obtain rfl := far (by omega)
      exact ⟨none,LoopRounds.last (by simp [starts_loop.body,step,push,convert,core.result.Result.ok,core.option.Try.branch,
        core.option.FromResidual.from_residual]),stopped none rfl⟩

/-- The number of a section among those of all files, if it exists. -/
def number (starts : List Std.U32) (s : bald_input_types.InputSectionId) : Option Nat :=
  match starts[s.file.val]?, starts[s.file.val+1]? with
  | some a, some b => if a.val + s.section.val < b.val then some (a.val + s.section.val) else none
  | _, _ => none

/-- The two words of a target that fits them. The low four bits tell the kind. -/
def packed (starts : List Std.U32) : Target → Option (Nat × Nat)
  | .Cand id offset => some (id.val * 16,offset.val)
  | .Absolute value addend => if signed 60 addend.val then some (addend.val % 2^60 * 16 + 1,value.val) else none
  | .Global id addend => some (id.val * 16 + 2,addend.val)
  | .Section s offset => if s.file.val < 2^28 then some (s.section.val * 2^32 + s.file.val * 16 + 3,offset.val) else none
  | .Merge space offset extra =>
    if space.val < 2^32 ∧ signed 28 extra.val then some (extra.val % 2^28 * 2^36 + space.val * 16 + 4,offset.val) else none
  | .UnmappedMerge s offset extra =>
    match number starts s with
    | some k => if signed 28 extra.val then some (extra.val % 2^28 * 2^36 + k * 16 + 5,offset.val) else none
    | none => none
  | .Indirect s addend => if s.file.val < 2^28 then some (s.sym.val * 2^32 + s.file.val * 16 + 6,addend.val) else none
  | .Lsda offset => some (7,offset.val)

private theorem get_index {α : Type} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

private theorem ordinal_exact (ctx : TargetContext) (s : bald_input_types.InputSectionId) (room : ctx.starts.val.length < Std.Usize.max) :
    ∃ o, ctx.ordinal s = ok o ∧ o.map (·.val) = number ctx.starts.val s := by
  have wide : (UScalar.cast .Usize s.file : Std.Usize).val = s.file.val := by simp
  have same : (alloc.vec.Vec.deref ctx.starts).val = ctx.starts.val := by simp [alloc.vec.Vec.deref]
  unfold TargetContext.ordinal number
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,bald_input_types.InputSectionId.impl.section,
    bald_input_types.SectionId.get,bind_ok,get_index,same,wide]
  cases first : ctx.starts.val[s.file.val]? with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some a =>
    have inside := (List.getElem?_eq_some_iff.mp first).1
    obtain ⟨n,add1,add2,isN⟩ := Straight.plusSize (UScalar.cast .Usize s.file) 1#usize (by
      rw [wide,show (1#usize : Std.Usize).val = 1 from rfl]; omega)
    have isN : n.val = s.file.val + 1 := by rw [isN,wide]; rfl
    simp only [core.option.Try.branch,bind_ok,add1,add2,lift,get_index,same,isN]
    cases second : ctx.starts.val[s.file.val+1]? with
    | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],rfl⟩
    | some b =>
      have top := Std.U32.checked_add_bv_spec a s.section
      have most : b.val ≤ Std.U32.max := by scalar_tac
      simp only [bind_ok]
      cases sum : Std.U32.checked_add a s.section with
      | none =>
        rw [sum] at top
        have top : Std.U32.max < a.val + s.section.val := top
        exact ⟨none,by simp [core.option.FromResidual.from_residual],by rw [ite_eq_right (by omega)]; rfl⟩
      | some k =>
        rw [sum] at top
        have isK : k.val = a.val + s.section.val := top.2.1
        refine ⟨if k.val < b.val then some k else none,by simp [core.bool.Bool.then_some],?_⟩
        rw [isK]; split
        · simp [isK]
        · rfl

/-- Kind, a field from bit 4 on and one from bit `k` on. -/
private theorem three (t lo hi x y : Std.U64) (k : Nat) (hk : k ≤ 64) (kind : t.val < 16) (hx : x.bv = lo.bv <<< 4) (hy : y.bv = hi.bv <<< k)
    (fits : lo.val * 16 + t.val < 2^k) (whole : lo.val * 16 < 2^64) :
    ((t ||| x) ||| y).val = hi.val * 2^k % 2^64 + lo.val * 16 + t.val := by
  have inner : (t.bv ||| x.bv).toNat = lo.val * 16 + t.val := by
    rw [BitVec.or_comm,hx,or_low _ _ 4 (by decide) kind]
    exact congrArg (· + t.val) (Nat.mod_eq_of_lt whole)
  show ((t.bv ||| x.bv) ||| y.bv).toNat = _
  rw [BitVec.or_comm,hy,or_low _ _ k hk (by rw [inner]; exact fits),inner,Nat.add_assoc]; rfl

private theorem limit_exact : bald_icf_types.target_record.FILE_LIMIT = ok 268435456#u32 := by
  unfold bald_icf_types.target_record.FILE_LIMIT bald_icf_types.target_record.FILE_BITS; rfl

private theorem pair_exact (tag : Nat) (t : Std.U64) (f i : Std.U32) (ht : t.val = tag) (small : tag < 16) :
    ∃ o, bald_icf_types.target_record.pair t f i = ok o ∧
      if f.val < 2^28 then ∃ h : Std.U64, o = some h ∧ h.val = i.val * 2^32 + f.val * 16 + tag else o = none := by
  have wf : (core.convert.num.FromU64U32.from f).val = f.val := up _
  have wi : (core.convert.num.FromU64U32.from i).val = i.val := up _
  obtain ⟨x,x1,x2,isX⟩ := left (core.convert.num.FromU64U32.from f) 4#i32 4 (by decide) rfl
  obtain ⟨y,y1,y2,isY⟩ := left (core.convert.num.FromU64U32.from i) 32#i32 32 (by decide) rfl
  have mostF : f.val < 2^32 := f.bv.isLt
  have mostI : i.val < 2^32 := i.bv.isLt
  unfold bald_icf_types.target_record.pair
  simp only [limit_exact,bind_ok,lift,x1,x2,y1,y2,core.bool.Bool.then_some]
  refine ⟨_,rfl,?_⟩
  have cond : (f < 268435456#u32) ↔ f.val < 2^28 := Iff.rfl
  by_cases h : f.val < 2^28
  · rw [ite_eq_left h,decide_eq_true (cond.mpr h)]
    refine ⟨_,rfl,?_⟩
    rw [three t _ _ x y 32 (by decide) (by omega) isX isY (by rw [wf]; omega) (by rw [wf]; omega),wf,wi,ht,Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h,decide_eq_false (fun g => h (cond.mp g))]; rfl

/-- A target that fits is packed, and any other goes to the pool. -/
theorem view_exact (ctx : TargetContext) (room : ctx.starts.val.length < Std.Usize.max) (t : Target) :
    match packed ctx.starts.val t with
    | some (h,v) => ∃ c, CompactTarget.from_view t ctx = ok c ∧ c.head.val = h ∧ c.value.val = v
    | none => CompactTarget.from_view t ctx = ctx.store t := by
  cases t with
  | Cand id offset =>
    have most : id.val < 2^32 := id.bv.isLt
    have wide : (UScalar.cast .U64 (UScalar.cast .Usize id : Std.Usize) : Std.U64).val = id.val := by simp
    obtain ⟨x,x1,x2,isX⟩ := left (UScalar.cast .U64 (UScalar.cast .Usize id : Std.Usize)) 4#i32 4 (by decide) rfl
    refine ⟨⟨x,offset⟩,by simp only [CompactTarget.from_view,CandidateId.index,bind_ok,lift,x1,x2],?_,rfl⟩
    show x.bv.toNat = _
    rw [isX,shl_nat]
    show (UScalar.cast .U64 (UScalar.cast .Usize id : Std.Usize) : Std.U64).val * 2^4 % 2^64 = _
    rw [wide]; omega
  | Absolute value addend =>
    obtain ⟨o,run,is⟩ := payload60 addend
    simp only [packed,CompactTarget.from_view,run,bind_ok]
    by_cases h : signed 60 addend.val = true
    · rw [ite_eq_left h] at is ⊢
      obtain ⟨p,rfl,isP⟩ := is
      obtain ⟨x,x1,x2,isX⟩ := left p 4#i32 4 (by decide) rfl
      refine ⟨⟨x ||| 1#u64,value⟩,by simp only [x1,x2,lift,bind_ok],?_,rfl⟩
      show (x.bv ||| 1#64).toNat = _
      rw [isX,or_low _ _ 4 (by decide) (by decide)]
      show p.val * 2^4 % 2^64 + 1 = _
      rw [isP]; omega
    · rw [ite_eq_right h] at is ⊢
      subst is; rfl
  | Global id addend =>
    have most : id.val < 2^32 := id.bv.isLt
    have wide : (core.convert.num.FromU64U32.from id).val = id.val := up _
    obtain ⟨x,x1,x2,isX⟩ := left (core.convert.num.FromU64U32.from id) 4#i32 4 (by decide) rfl
    refine ⟨⟨x ||| 2#u64,addend⟩,by simp only [CompactTarget.from_view,x1,x2,lift,bind_ok],?_,rfl⟩
    show (x.bv ||| 2#64).toNat = _
    rw [isX,or_low _ _ 4 (by decide) (by decide)]
    show (core.convert.num.FromU64U32.from id).val * 2^4 % 2^64 + 2 = _
    rw [wide]; omega
  | «Section» s offset =>
    obtain ⟨o,run,is⟩ := pair_exact 3 3#u64 s.file s.section rfl (by decide)
    simp only [packed,CompactTarget.from_view,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.get,
      bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.get,run,bind_ok]
    by_cases h : s.file.val < 2^28
    · rw [ite_eq_left h] at is ⊢
      obtain ⟨p,rfl,isP⟩ := is
      exact ⟨⟨p,offset⟩,rfl,isP,rfl⟩
    · rw [ite_eq_right h] at is ⊢
      subst is; rfl
  | Merge space offset extra =>
    obtain ⟨n,called,fine,far⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec space)
    obtain ⟨o,run,is⟩ := payload28 extra
    have cap : Std.U32.max = 2^32 - 1 := by scalar_tac
    simp only [packed,CompactTarget.from_view,called,run,bind_ok]
    by_cases a : space.val < 2^32
    · obtain ⟨m,rfl,isM⟩ := fine (by omega)
      by_cases h : signed 28 extra.val = true
      · rw [ite_eq_left h] at is
        obtain ⟨p,rfl,isP⟩ := is
        rw [ite_eq_left ⟨a,h⟩]
        have wide : (core.convert.num.FromU64U32.from m).val = m.val := up _
        obtain ⟨x,x1,x2,isX⟩ := left (core.convert.num.FromU64U32.from m) 4#i32 4 (by decide) rfl
        obtain ⟨y,y1,y2,isY⟩ := left p 36#i32 36 (by decide) rfl
        refine ⟨⟨(4#u64 ||| x) ||| y,offset⟩,by simp only [x1,x2,y1,y2,lift,bind_ok],?_,rfl⟩
        show ((4#u64 ||| x) ||| y).val = _
        rw [three 4#u64 _ _ x y 36 (by decide) (by decide) isX isY (by rw [wide,isM,show (4#u64 : Std.U64).val = 4 from rfl]; omega)
          (by rw [wide,isM]; omega),wide,isM,isP,show (4#u64 : Std.U64).val = 4 from rfl]
        omega
      · rw [ite_eq_right h] at is; subst is
        rw [ite_eq_right (fun g => h g.2)]
    · obtain rfl := far (by omega)
      rw [ite_eq_right (fun g => a g.1)]
  | UnmappedMerge s offset extra =>
    obtain ⟨k,called,isK⟩ := ordinal_exact ctx s room
    obtain ⟨o,run,is⟩ := payload28 extra
    simp only [packed,CompactTarget.from_view,called,run,bind_ok,← isK]
    cases k with
    | none => rfl
    | some k =>
      have most : k.val < 2^32 := k.bv.isLt
      simp only [Option.map_some]
      by_cases h : signed 28 extra.val = true
      · rw [ite_eq_left h] at is ⊢
        obtain ⟨p,rfl,isP⟩ := is
        have wide : (core.convert.num.FromU64U32.from k).val = k.val := up _
        obtain ⟨x,x1,x2,isX⟩ := left (core.convert.num.FromU64U32.from k) 4#i32 4 (by decide) rfl
        obtain ⟨y,y1,y2,isY⟩ := left p 36#i32 36 (by decide) rfl
        refine ⟨⟨(5#u64 ||| x) ||| y,offset⟩,by simp only [x1,x2,y1,y2,lift,bind_ok],?_,rfl⟩
        show ((5#u64 ||| x) ||| y).val = _
        rw [three 5#u64 _ _ x y 36 (by decide) (by decide) isX isY (by rw [wide,show (5#u64 : Std.U64).val = 5 from rfl]; omega)
          (by rw [wide]; omega),wide,isP,show (5#u64 : Std.U64).val = 5 from rfl]
        omega
      · rw [ite_eq_right h] at is ⊢; subst is; rfl
  | Indirect s addend =>
    obtain ⟨o,run,is⟩ := pair_exact 6 6#u64 s.file s.sym rfl (by decide)
    simp only [packed,CompactTarget.from_view,bald_input_types.FileId.get,bald_input_types.SymbolId.get,run,bind_ok]
    by_cases h : s.file.val < 2^28
    · rw [ite_eq_left h] at is ⊢
      obtain ⟨p,rfl,isP⟩ := is
      exact ⟨⟨p,addend⟩,rfl,isP,rfl⟩
    · rw [ite_eq_right h] at is ⊢
      subst is; rfl
  | Lsda offset => exact ⟨⟨7#u64,offset⟩,rfl,rfl,rfl⟩

private theorem low4 (h : Std.U64) (k : Nat) (kind : h.val % 16 = k) (t : Std.U64) (is : t.val = k) : h &&& 15#u64 = t := by
  refine UScalar.eq_of_val_eq ?_
  show (h.bv &&& 15#64).toNat = _
  rw [and_low h.bv 4 _ rfl,is]; exact kind

private theorem small (x : Std.U64) (n : Nat) (is : x.val % 2^32 = n) : (UScalar.cast .U32 x : Std.U32).val = n := by
  rw [← is]; exact UScalar.cast_val_eq _ _

private theorem index_back (x : Std.U32) : CandidateId.from_usize_unchecked (UScalar.cast .Usize x) = ok x ∧
    bald_input_types.FileId.from_usize_unchecked (UScalar.cast .Usize x) = ok x ∧
    bald_input_types.SectionId.from_usize_unchecked (UScalar.cast .Usize x) = ok x ∧
    bald_input_types.SymbolId.from_usize_unchecked (UScalar.cast .Usize x) = ok x := by
  have wide (y : Std.U32) : (UScalar.cast .Usize y : Std.Usize).val = y.val := by simp
  have back : (UScalar.cast .U32 (UScalar.cast .Usize x : Std.Usize) : Std.U32) = x := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,wide]
    exact Nat.mod_eq_of_lt x.bv.isLt
  have most : (UScalar.cast .Usize x : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
    show (UScalar.cast .Usize x : Std.Usize).val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val
    rw [wide,wide]
    have : x.val < 2^32 := x.bv.isLt
    have : core.num.U32.MAX.val = 2^32 - 1 := by decide
    omega
  have fits : massert ((UScalar.cast .Usize x : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX) = ok () := Straight.holds _ most
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [CandidateId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,bald_input_types.SectionId.from_usize_unchecked,
      bald_input_types.SymbolId.from_usize_unchecked,back,fits,lift,bind_ok]

private theorem file_exact (h : Std.U64) : ∃ f, bald_icf_types.target_record.file h = ok f ∧ f.val = h.val / 16 % 2^28 := by
  obtain ⟨x,x1,x2,isX⟩ := right h 4#i32 4 (by decide) rfl
  have minus : (268435456#u32 : Std.U32) - 1#u32 = ok 268435455#u32 := by rfl
  have minus' : Std.U32.wrapping_sub 268435456#u32 1#u32 = 268435455#u32 := by rfl
  unfold bald_icf_types.target_record.file
  refine ⟨_,by simp only [x1,x2,limit_exact,minus,minus',lift,bind_ok]; rfl,?_⟩
  refine small _ _ ?_
  show (x.bv &&& (core.convert.num.FromU64U32.from 268435455#u32).bv).toNat % 2^32 = _
  rw [and_low x.bv 28 _ (by rfl)]
  show x.val % 2^28 % 2^32 = _
  rw [isX]; omega

private theorem section_back (ctx : TargetContext) (starts : Numbered ctx.starts.val) (s : bald_input_types.InputSectionId) (k : Std.U32)
    (is : number ctx.starts.val s = some k.val) : TargetContext.section ctx k = ok s := by
  unfold number at is
  cases first : ctx.starts.val[s.file.val]? with
  | none => simp [first] at is
  | some a =>
    cases second : ctx.starts.val[s.file.val+1]? with
    | none => simp [first,second] at is
    | some b =>
      simp only [first,second] at is
      split at is
      case isFalse => simp at is
      rename_i inside
      have isK : a.val + s.section.val = k.val := by simpa using is
      obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.mp first
      obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.mp second
      have order := List.pairwise_iff_getElem.mp starts.rising
      have same : (alloc.vec.Vec.deref ctx.starts).val = ctx.starts.val := by simp [alloc.vec.Vec.deref]
      obtain ⟨cut,search,isCut⟩ := Straight.result (core.slice.Slice.partition_point.spec
        TargetContext.section.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool (alloc.vec.Vec.deref ctx.starts) k (s.file.val+1)
        (by rw [same]; omega) (fun i hi => by
          have hi' : i < ctx.starts.val.length := by rw [← same]; exact hi
          have look : (alloc.vec.Vec.deref ctx.starts).val[i] = ctx.starts.val[i] := by simp only [same]
          show TargetContext.section.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut k _ = _
          unfold TargetContext.section.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut
          rw [look]
          congr 2
          refine decide_eq_decide.mpr ?_
          show ctx.starts.val[i].val ≤ k.val ↔ _
          constructor
          · intro le
            by_contra far
            have : ctx.starts.val[s.file.val+1].val ≤ ctx.starts.val[i].val := by
              rcases Nat.lt_or_ge (s.file.val+1) i with lt | ge
              · exact order _ _ h2 hi' lt
              · have e : i = s.file.val+1 := by omega
                subst e; exact Nat.le_refl _
            rw [e2] at this; omega
          · intro lt
            have : ctx.starts.val[i].val ≤ ctx.starts.val[s.file.val].val := by
              rcases Nat.lt_or_ge i s.file.val with lt | ge
              · exact order _ _ hi' h1 lt
              · have e : i = s.file.val := by omega
                subst e; exact Nat.le_refl _
            rw [e1] at this; omega))
      obtain ⟨f,sub1,sub2,isF⟩ := Straight.minusSize cut 1#usize (by rw [isCut]; exact Nat.le_add_left _ _)
      have isF : f.val = s.file.val := by rw [isF,isCut]; rfl
      obtain ⟨x,read_,isX⟩ := Straight.result (alloc.vec.Vec.index_usize_spec ctx.starts f (by show f.val < ctx.starts.val.length; omega))
      have isX : x = a := by rw [isX,← e1]; simp only [isF]
      subst isX
      obtain ⟨d,dif1,dif2,isD⟩ := Straight.minus32 k x (by omega)
      have isD : d = s.section := UScalar.eq_of_val_eq (by rw [isD]; omega)
      have fileC : f = UScalar.cast .Usize s.file := UScalar.eq_of_val_eq (by rw [isF]; simp)
      obtain ⟨_,b1,b2,_⟩ := index_back s.file
      obtain ⟨_,_,b3,_⟩ := index_back s.section
      unfold TargetContext.section
      rw [fileC] at sub1 sub2 read_
      rw [isD] at dif1 dif2
      simp only [search,sub1,sub2,lift,bind_ok,alloc.vec.Vec.index_slice_index,read_,dif1,dif2,
        bald_input_types.InputSectionId.from_usize_unchecked,b1,b3,bald_input_types.InputSectionId.new]

private theorem signed_back (x : Std.U64) (h p b k : Nat) (hb : b + k = 64) (hk : 4 ≤ k) (hb' : 1 ≤ b) (is : h = x.val % 2^b * 2^k + p) (low : p < 2^k)
    (fits : signed b x.val = true) : (if h < 2^63 then h / 2^k else h / 2^k + 2^64 - 2^(64-k)) = x.val := by
  have top : x.val < 2^64 := x.bv.isLt
  have pos := Nat.two_pow_pos k
  have cut : h / 2^k = x.val % 2^b := by
    rw [is,Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt low,Nat.add_zero]
  have half : 2^63 = 2^(b-1) * 2^k := by rw [← Nat.pow_add]; congr 1; omega
  have twice : 2^b = 2^(b-1) + 2^(b-1) := by rw [← Nat.two_mul,← Nat.pow_succ']; congr 1; omega
  have all : 2^64 = 2^b * 2^k := by rw [← Nat.pow_add,hb]
  have side : h < 2^63 ↔ x.val % 2^b < 2^(b-1) := by
    rw [half,← cut,Nat.div_lt_iff_lt_mul pos]
  have eq64 : 2^(64-k) = 2^b := by congr 1; omega
  have least : 2^b ≤ 2^60 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [signed,Bool.or_eq_true,decide_eq_true_eq] at fits
  rw [cut,eq64]
  rcases fits with small | big
  · have : x.val % 2^b = x.val := Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left (side.mpr (by omega)),this]
  · have wrap : x.val % 2^b = x.val - (2^64 - 2^b) := by
      have : x.val = (x.val - (2^64 - 2^b)) + 2^b * (2^k - 1) := by
        rw [Nat.mul_sub,← all,Nat.mul_one]; omega
      conv => lhs; rw [this]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_right (fun g => by have := side.mp g; omega),wrap]; omega

/-- The two words give the target back. -/
theorem packed_back (ctx : TargetContext) (starts : Numbered ctx.starts.val) (t : Target) (c : CompactTarget)
    (h : packed ctx.starts.val t = some (c.head.val,c.value.val)) : c.identity ctx = ok t := by
  obtain ⟨head,value⟩ := c
  obtain ⟨r4,r41,r42,isR4⟩ := right head 4#i32 4 (by decide) rfl
  obtain ⟨r32,r321,r322,isR32⟩ := right head 32#i32 32 (by decide) rfl
  obtain ⟨a4,a41,a42,isA4⟩ := arith head 4#i32 4 (by decide) rfl
  obtain ⟨a36,a361,a362,isA36⟩ := arith head 36#i32 36 (by decide) rfl
  obtain ⟨f,file_,isF⟩ := file_exact head
  unfold CompactTarget.identity
  cases t with
  | Cand id offset =>
    simp only [packed,Option.some.injEq,Prod.mk.injEq] at h
    have most : id.val < 2^32 := id.bv.isLt
    have which : (UScalar.cast .U32 r4 : Std.U32) = id := UScalar.eq_of_val_eq (small _ _ (by rw [isR4]; omega))
    simp only [low4 head 0 (by omega) 0#u64 rfl,lift,bind_ok,r41,r42,which,(index_back id).1]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | Absolute v addend =>
    simp only [packed] at h
    split at h <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    rename_i fits
    have which : (IScalar.hcast .U64 a4 : Std.U64) = addend := UScalar.eq_of_val_eq (by
      rw [isA4]; exact signed_back addend head.val 1 60 4 rfl (by decide) (by decide) h.1.symm (by decide) fits)
    simp only [low4 head 1 (by omega) 1#u64 rfl,lift,bind_ok,a41,a42,which]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | Global id addend =>
    simp only [packed,Option.some.injEq,Prod.mk.injEq] at h
    have most : id.val < 2^32 := id.bv.isLt
    have which : (UScalar.cast .U32 r4 : Std.U32) = id := UScalar.eq_of_val_eq (small _ _ (by rw [isR4]; omega))
    simp only [low4 head 2 (by omega) 2#u64 rfl,lift,bind_ok,r41,r42,which]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | «Section» s offset =>
    simp only [packed] at h
    split at h <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    have most : s.section.val < 2^32 := s.section.bv.isLt
    have one : f = s.file := UScalar.eq_of_val_eq (by rw [isF]; omega)
    have two : (UScalar.cast .U32 r32 : Std.U32) = s.section := UScalar.eq_of_val_eq (small _ _ (by rw [isR32]; omega))
    simp only [low4 head 3 (by omega) 3#u64 rfl,lift,bind_ok,file_,r321,r322,one,two,bald_input_types.InputSectionId.from_u32,
      bald_input_types.FileId.from_u32,bald_input_types.SectionId.from_u32,bald_input_types.InputSectionId.new]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | Merge space offset extra =>
    simp only [packed] at h
    split at h <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    rename_i fits
    have one : core.convert.num.FromU64U32.from (UScalar.cast .U32 r4) = space :=
      UScalar.eq_of_val_eq (by rw [up]; exact small _ _ (by rw [isR4]; omega))
    have two : (IScalar.hcast .U64 a36 : Std.U64) = extra := UScalar.eq_of_val_eq (by
      rw [isA36]; exact signed_back extra head.val (space.val * 16 + 4) 28 36 rfl (by decide) (by decide) (by omega) (by omega) fits.2)
    simp only [low4 head 4 (by omega) 4#u64 rfl,lift,bind_ok,r41,r42,a361,a362,one,two]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | UnmappedMerge s offset extra =>
    simp only [packed] at h
    split at h
    case h_2 => simp at h
    rename_i k isK
    split at h <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    rename_i fits
    have most : k < 2^32 := by
      unfold number at isK
      split at isK <;> try simp at isK
      rename_i b _ _
      have : b.val < 2^32 := b.bv.isLt
      omega
    have one : (UScalar.cast .U32 r4 : Std.U32).val = k := small _ _ (by rw [isR4]; omega)
    have two : (IScalar.hcast .U64 a36 : Std.U64) = extra := UScalar.eq_of_val_eq (by
      rw [isA36]; exact signed_back extra head.val (k * 16 + 5) 28 36 rfl (by decide) (by decide) (by omega) (by omega) fits)
    simp only [low4 head 5 (by omega) 5#u64 rfl,lift,bind_ok,r41,r42,a361,a362,two,section_back ctx starts s _ (by rw [one]; exact isK)]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | Indirect s addend =>
    simp only [packed] at h
    split at h <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    have most : s.sym.val < 2^32 := s.sym.bv.isLt
    have one : f = s.file := UScalar.eq_of_val_eq (by rw [isF]; omega)
    have two : (UScalar.cast .U32 r32 : Std.U32) = s.sym := UScalar.eq_of_val_eq (small _ _ (by rw [isR32]; omega))
    simp only [low4 head 6 (by omega) 6#u64 rfl,lift,bind_ok,file_,r321,r322,one,two,bald_input_types.InputSymbolId.from_usize_unchecked,
      (index_back s.file).2.1,(index_back s.sym).2.2.2,bald_input_types.InputSymbolId.new]
    rw [UScalar.eq_of_val_eq h.2]
    rfl
  | Lsda offset =>
    simp only [packed,Option.some.injEq,Prod.mk.injEq] at h
    simp only [low4 head 7 (by omega) 7#u64 rfl,lift,bind_ok]
    rw [UScalar.eq_of_val_eq h.2]
    rfl

/-- A wide record gives what the pool holds at its index. -/
private theorem wide_back (ctx : TargetContext) (c : CompactTarget) (t : Target) (kind : c.head.val % 16 = 15)
    (kept : ctx.wide.val[c.head.val / 16]? = some t) : c.identity ctx = ok t := by
  obtain ⟨r4,r41,r42,isR4⟩ := right c.head 4#i32 4 (by decide) rfl
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp kept
  have cap : ctx.wide.val.length ≤ Std.Usize.max := by scalar_tac
  obtain ⟨i,convert,isI⟩ : ∃ i : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from r4 = ok (.Ok i) ∧ i.val = r4.val := by
    obtain ⟨o,run,fine,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec r4)
    obtain ⟨i,rfl,isI⟩ := fine (by rw [isR4]; omega)
    exact ⟨i,run,isI⟩
  obtain ⟨x,read_,isX⟩ := Straight.result (alloc.vec.Vec.index_usize_spec ctx.wide i (by show i.val < ctx.wide.val.length; rw [isI,isR4]; exact inside))
  have isR4 : r4.val = c.head.val / 16 := isR4
  have isX : x = t := by rw [isX,← is]; simp only [isI,isR4]
  subst isX
  have look : TargetContext.wide_identity ctx r4 = ok x := by
    unfold TargetContext.wide_identity bald_par.Mutex.with
    show (do let (r,_) ← TargetContext.wide_identity.closure.Insts.CoreOpsFunctionFnOnceTupleMut2VecTargetTarget.call_once r4 ctx.wide; ok r) = _
    unfold TargetContext.wide_identity.closure.Insts.CoreOpsFunctionFnOnceTupleMut2VecTargetTarget.call_once
    simp only [convert,bind_ok,core.result.Result.expect,alloc.vec.Vec.index_slice_index,read_]
    simp
  unfold CompactTarget.identity
  simp only [low4 c.head 15 kind 15#u64 rfl,lift,bind_ok,r41,r42]
  exact look

/-- Storing a target appends it to the pool, and the record it gives has its index there. A later lookup finds it, whatever was
stored since. -/
theorem pool_exact (ctx : TargetContext) (t : Target) (room : ctx.wide.val.length < 2^60) (space : ctx.wide.val.length < Std.Usize.max) :
    ∃ c, ctx.store t = ok c ∧ c.head.val = ctx.wide.val.length * 16 + 15 ∧
      (∃ index pool, TargetContext.store.closure.Insts.CoreOpsFunctionFnOnceTupleMut2VecTargetU64.call_once t ctx.wide = ok (index,pool) ∧
        pool.val = ctx.wide.val ++ [t]) ∧
      ∀ later : TargetContext, (∃ more, later.wide.val = ctx.wide.val ++ t :: more) → c.identity later = ok t := by
  let index : Std.U64 := UScalar.cast .U64 (alloc.vec.Vec.len ctx.wide)
  have isIndex : index.val = ctx.wide.val.length := by
    show (UScalar.cast .U64 (alloc.vec.Vec.len ctx.wide) : Std.U64).val = _
    rw [UScalar.cast_val_eq]
    have : (alloc.vec.Vec.len ctx.wide).val = ctx.wide.val.length := by simp
    rw [this]; exact Nat.mod_eq_of_lt (Nat.lt_trans room (by decide))
  obtain ⟨pool,push,isPool⟩ := Straight.result (alloc.vec.Vec.push_spec ctx.wide t (by scalar_tac))
  have locked : TargetContext.store.closure.Insts.CoreOpsFunctionFnOnceTupleMut2VecTargetU64.call_once t ctx.wide = ok (index,pool) := by
    unfold TargetContext.store.closure.Insts.CoreOpsFunctionFnOnceTupleMut2VecTargetU64.call_once
    simp only [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,bind_ok,core.result.Result.expect,push]
    rfl
  obtain ⟨top,top1,top2,isTop⟩ := right core.num.U64.MAX 4#i32 4 (by decide) rfl
  obtain ⟨x,x1,x2,isX⟩ := left index 4#i32 4 (by decide) rfl
  have fits : massert (index ≤ top) = ok () := Straight.holds _ (by
    show index.val ≤ top.val
    rw [isTop,isIndex,show core.num.U64.MAX.val = 2^64 - 1 by decide]; omega)
  have head : (x ||| 15#u64).val = ctx.wide.val.length * 16 + 15 := by
    show (x.bv ||| 15#64).toNat = _
    rw [isX,or_low _ _ 4 (by decide) (by decide)]
    show index.val * 2^4 % 2^64 + 15 = _
    rw [isIndex]; omega
  refine ⟨⟨x ||| 15#u64,0#u64⟩,?_,head,⟨index,pool,locked,isPool⟩,?_⟩
  · unfold TargetContext.store bald_par.Mutex.with
    show (do
      let index ← (do let (r,_) ← TargetContext.store.closure.Insts.CoreOpsFunctionFnOnceTupleMut2VecTargetU64.call_once t ctx.wide; ok r)
      _) = _
    rw [locked]
    have first_ : (do let (r,_) ← (ok (index,pool) : Result (Std.U64 × alloc.vec.Vec Target)); ok r) = ok index := by simp
    refine (congrArg (· >>= _) first_).trans ((Straight.pass rfl _).trans ?_)
    simp only [bind_ok,top1,top2,lift,fits,x1,x2,WIDE]
  · rintro later ⟨more,is⟩
    exact wide_back later _ t (by rw [head]; omega) (by rw [head,is]; simp [show (ctx.wide.val.length * 16 + 15) / 16 = ctx.wide.val.length by omega])


/-! # Comparing -/

private theorem eq_exact (t u : Target) : bald_icf_types.Target.Insts.CoreCmpPartialEqTarget.eq t u = ok (open Classical in decide (t = u)) := by
  have cand (x y : Std.U32) : CandidateId.Insts.CoreCmpPartialEqCandidateId.eq x y = ok (decide (x = y)) := rfl
  have sect (x y : bald_input_types.InputSectionId) :
      bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq x y = ok (open Classical in decide (x = y)) := by
    obtain ⟨f,s⟩ := x; obtain ⟨g,t⟩ := y
    by_cases a : f = g <;> by_cases b : s = t <;>
      simp [bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
        bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,a,b]
  have symb (x y : bald_input_types.InputSymbolId) :
      bald_input_types.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq x y = ok (open Classical in decide (x = y)) := by
    obtain ⟨f,s⟩ := x; obtain ⟨g,t⟩ := y
    by_cases a : f = g <;> by_cases b : s = t <;>
      simp [bald_input_types.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
        bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,a,b]
  unfold bald_icf_types.Target.Insts.CoreCmpPartialEqTarget.eq
  cases t <;> cases u <;> simp only [Aeneas.Std.Discriminant.read_discriminant,bald_icf_types.Target.read_discriminant]
  case Cand.Cand x p y q => by_cases a : p = q <;> by_cases b : x = y <;> simp [lift,cand,a,b]
  case Absolute.Absolute x p y q => by_cases a : x = y <;> by_cases b : p = q <;> simp [lift,a,b]
  case Global.Global x p y q => by_cases a : x = y <;> by_cases b : p = q <;> simp [lift,a,b]
  case Section.Section x p y q => by_cases a : p = q <;> by_cases b : x = y <;> simp [lift,sect,a,b]
  case Merge.Merge x p e y q f => by_cases a : x = y <;> by_cases b : p = q <;> by_cases c : e = f <;> simp [lift,a,b,c]
  case UnmappedMerge.UnmappedMerge x p e y q f =>
    by_cases a : x = y <;> by_cases b : p = q <;> by_cases c : e = f <;> simp [lift,sect,a,b,c]
  case Indirect.Indirect x p y q => by_cases a : p = q <;> by_cases b : x = y <;> simp [lift,symb,a,b]
  case Lsda.Lsda p q => by_cases a : p = q <;> simp [lift,a]
  all_goals
    simp

/-- `c` stands for `t`, in its words or in the pool. A candidate always fits its words. -/
def Holds (ctx : TargetContext) (c : CompactTarget) (t : Target) : Prop :=
  packed ctx.starts.val t = some (c.head.val,c.value.val) ∨
    c.head.val % 16 = 15 ∧ ctx.wide.val[c.head.val / 16]? = some t ∧ ∀ id offset, t ≠ .Cand id offset

open Classical in
/-- Two targets compare equal exactly if they mean the same, wherever they are kept: candidates by class and offset, and all
others by every field. -/
theorem equal_exact (ctx : TargetContext) (starts : Numbered ctx.starts.val) (classes : Slice Std.U32) (a b : CompactTarget) (t u : Target)
    (ha : Holds ctx a t) (hb : Holds ctx b u) (known : ∀ id offset, t = .Cand id offset ∨ u = .Cand id offset → id.val < classes.val.length) :
    targets_equal classes a b ctx = ok (match t, u with
      | .Cand x p, .Cand y q => decide ((classes.val[x.val]?.map (·.val)) = classes.val[y.val]?.map (·.val) ∧ p = q)
      | _, _ => decide (t = u)) := by
  have back (c : CompactTarget) (t : Target) (h : Holds ctx c t) : c.identity ctx = ok t :=
    h.elim (packed_back ctx starts t c) fun w => wide_back ctx c t w.1 w.2.1
  -- The kind of a record that stands for a candidate, and what it reads as.
  have kinds (c : CompactTarget) (t : Target) (h : Holds ctx c t) :
      c.candidate = ok (match t with | .Cand id offset => some (id,offset) | _ => none) ∧
        c.is_wide = ok (decide (c.head.val % 16 = 15)) := by
    have wide : c.is_wide = ok (decide (c.head.val % 16 = 15)) := by
      unfold CompactTarget.is_wide WIDE
      simp only [lift,bind_ok]
      congr 1; refine decide_eq_decide.mpr ⟨fun e => ?_,fun e => low4 c.head 15 e 15#u64 rfl⟩
      exact (and_low c.head.bv 4 15#64 rfl).symm.trans (congrArg (·.val) e)
    refine ⟨?_,wide⟩
    unfold CompactTarget.candidate
    simp only [lift,bind_ok]
    by_cases zero : c.head.val % 16 = 0
    · obtain ⟨r4,r41,r42,isR4⟩ := right c.head 4#i32 4 (by decide) rfl
      obtain ⟨id,offset,rfl⟩ : ∃ id offset, t = .Cand id offset := by
        rcases h with h | h
        · cases t with
          | Cand id offset => exact ⟨id,offset,rfl⟩
          | _ => simp only [packed] at h; (repeat' split at h) <;> (simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h; try omega)
        · omega
      have h : packed ctx.starts.val (.Cand id offset) = some (c.head.val,c.value.val) := h.resolve_right fun w => w.2.2 id offset rfl
      simp only [packed,Option.some.injEq,Prod.mk.injEq] at h
      have most : id.val < 2^32 := id.bv.isLt
      have which : (UScalar.cast .U32 r4 : Std.U32) = id := UScalar.eq_of_val_eq (small _ _ (by rw [isR4]; omega))
      rw [low4 c.head 0 zero 0#u64 rfl]
      simp [core.bool.Bool.then,CompactTarget.candidate.closure.Insts.CoreOpsFunctionFnOnceTuplePairCandidateIdU64.call_once,r41,r42,lift,which,
        (index_back id).1]
      exact (UScalar.eq_of_val_eq h.2).symm
    · have not_ : ¬ c.head &&& 15#u64 = 0#u64 := fun e => zero ((and_low c.head.bv 4 15#64 rfl).symm.trans (congrArg (·.val) e))
      have other : ∀ id offset, t ≠ .Cand id offset := by
        rintro id offset rfl
        rcases h with h | h
        · simp only [packed,Option.some.injEq,Prod.mk.injEq] at h; omega
        · exact h.2.2 id offset rfl
      cases t with
      | Cand id offset => exact absurd rfl (other id offset)
      | _ => simp [core.bool.Bool.then,not_]
  have static : a.same_static b ctx = ok (decide (t = u)) := by
    unfold CompactTarget.same_static
    rw [(kinds a t ha).2,(kinds b u hb).2,back a t ha,back b u hb]
    simp only [bind_ok,eq_exact]
    by_cases wa : a.head.val % 16 = 15
    · rw [ite_eq_left (by simpa using wa)]
    · by_cases wb : b.head.val % 16 = 15
      · rw [ite_eq_right (by simpa using wa),ite_eq_left (by simpa using wb)]
      · rw [ite_eq_right (by simpa using wa),ite_eq_right (by simpa using wb)]
        have pa := ha.resolve_right fun w => wa w.1
        have pb := hb.resolve_right fun w => wb w.1
        by_cases same : t = u
        · subst same
          rw [pa] at pb
          simp only [Option.some.injEq,Prod.mk.injEq] at pb
          simp [UScalar.eq_of_val_eq pb.1,UScalar.eq_of_val_eq pb.2]
        · have : ¬ (a.head = b.head ∧ a.value = b.value) := by
            rintro ⟨h1,h2⟩
            have e : a = b := by cases a; cases b; simp_all
            have x := back a t ha
            rw [e,back b u hb] at x
            exact same (by simpa using x.symm)
          by_cases h1 : a.head = b.head
          · have h2 : ¬ a.value = b.value := fun h => this ⟨h1,h⟩
            simp [h1,h2,same]
          · simp [h1,same]
  unfold targets_equal
  rw [(kinds a t ha).1,(kinds b u hb).1]
  cases t with
  | Cand x p =>
    cases u with
    | Cand y q =>
      have hx := known x p (.inl rfl)
      have hy := known y q (.inr rfl)
      have wide (y : Std.U32) : (UScalar.cast .Usize y : Std.Usize).val = y.val := by simp
      obtain ⟨m,read1,isM⟩ := Straight.result (Slice.index_usize_spec classes (UScalar.cast .Usize x) (by rw [wide]; exact hx))
      obtain ⟨n,read2,isN⟩ := Straight.result (Slice.index_usize_spec classes (UScalar.cast .Usize y) (by rw [wide]; exact hy))
      have isM : classes.val[x.val]? = some m := by rw [List.getElem?_eq_getElem hx,isM]; simp only [wide]
      have isN : classes.val[y.val]? = some n := by rw [List.getElem?_eq_getElem hy,isN]; simp only [wide]
      simp only [CandidateId.index,bind_ok]
      show (do
        let i1 ← Slice.index_usize classes (UScalar.cast .Usize x)
        let i3 ← Slice.index_usize classes (UScalar.cast .Usize y)
        if i1 = i3 then ok (decide (p = q)) else ok false) = _
      rw [read1,read2]
      simp only [bind_ok,isM,isN,Option.map_some,Option.some.injEq]
      by_cases e : m = n
      · subst e; simp
      · have : m.val ≠ n.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e,this]
    | _ => simpa using static
  | _ => simpa using static

#print axioms starts_exact
#print axioms view_exact
#print axioms packed_back
#print axioms pool_exact
#print axioms equal_exact
end TargetRecords
