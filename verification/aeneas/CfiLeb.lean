import LebUnsigned
import EhFrameRewrite

/-! The LEB128 operands of a CFI program. A number is cut to the size of an address. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_rewrite
set_option linter.unusedSimpArgs false
namespace CfiLeb

/-- Why a record cannot be converted. -/
inductive Kind where
  | missing
  | invalid
  | large
  | opcode (op : Std.U8)
deriving DecidableEq

def kind : Failure → Kind
  | .Missing _ => .missing
  | .Invalid _ => .invalid
  | .TooLarge _ _ => .large
  | .Opcode op => .opcode op

def bits : Nat := System.Platform.numBits

/-- The most bytes that a number can take: ten for 64 bits. -/
def digits : Nat := (bits + 6) / 7

/-- The number at `at_`, and the offset after it. -/
def uleb (l : List Std.U8) (at_ : Nat) : Except Kind (Nat × Nat) :=
  let k := (l.drop at_).findIdx (fun b => b.val < 128)
  if digits ≤ k then .error .invalid
  else if k < (l.drop at_).length then .ok (bald_binary_read.value ((l.drop at_).take (k + 1)) % 2 ^ bits,at_ + k + 1)
  else .error .missing

/-- The crate gives this value, or an error of this kind. -/
def Gives {α β : Type} (same : α → β → Prop) (x : Except Kind α) (out : core.result.Result β Failure) : Prop :=
  match x,out with
  | .ok a,.Ok b => same a b
  | .error k,.Err f => kind f = k
  | _,_ => False

theorem goes {T : Type} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok a : core.result.Result T Failure) =
    ok (.Continue a) := by simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem stops {T : Type} (e : Failure) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T Failure) =
    ok (.Break (.Err e)) := by simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem raises {T : Type} (e : Failure) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame Failure) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem bits_cases : bits = 32 ∨ bits = 64 := System.Platform.numBits_eq

private theorem found {l : List Std.U8} {k : Nat} (o : bald_binary_read.Open l k) (lt : k < l.length) (last : l[k].val < 128) :
    l.findIdx (fun b => b.val < 128) = k := by
  rw [List.findIdx_eq lt]
  exact ⟨by simpa using last,fun i h => by have := o.2 i (by omega) h; simpa using this⟩

private theorem past {l : List Std.U8} {k : Nat} (o : bald_binary_read.Open l k) : k ≤ l.findIdx (fun b => b.val < 128) := by
  by_contra h
  have low : l.findIdx (fun b => b.val < 128) < l.length := by have := o.1; omega
  have small := List.findIdx_getElem (w := low)
  have := o.2 _ low (by omega)
  simp only [decide_eq_true_eq] at small
  omega

private theorem shifted (x : Std.Usize) (s : Std.U32) (h : s.val < bits) : ∃ z : Std.Usize, x <<< s = ok z ∧ Std.Usize.wrapping_shl x s = z ∧
    z.val = (x.val * 2 ^ s.val) % 2 ^ bits := by
  refine ⟨_,Straight.shlBy x s h,(UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt h)),?_⟩
  change (x.bv <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rfl

/-- Digits above the ones before them, cut to the size of an address. -/
private theorem cut (v d n : Nat) (near : n < bits) (small : v < 2 ^ n) :
    (v % 2 ^ bits ||| d * 2 ^ n % 2 ^ bits) = (v + d * 2 ^ n) % 2 ^ bits := by
  obtain ⟨q,split⟩ : ∃ q, 2 ^ bits = 2 ^ q * 2 ^ n := ⟨bits - n,by rw [← Nat.pow_add]; congr 1; omega⟩
  have pos : 0 < 2 ^ q := Nat.two_pow_pos q
  have one : 2 ^ n ≤ 2 ^ q * 2 ^ n := Nat.le_mul_of_pos_left _ pos
  have rest := Nat.mod_lt d pos
  have high : d % 2 ^ q * 2 ^ n + 2 ^ n ≤ 2 ^ q * 2 ^ n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ rest
  rw [split,Nat.mul_mod_mul_right,Nat.mod_eq_of_lt (a := v) (b := 2 ^ q * 2 ^ n) (by omega)]
  have joined := Nat.shiftLeft_add_eq_or_of_lt small (d % 2 ^ q)
  rw [Nat.shiftLeft_eq] at joined
  rw [Nat.or_comm,← joined]
  have whole : v + d * 2 ^ n = (d % 2 ^ q * 2 ^ n + v) + (d / 2 ^ q) * (2 ^ q * 2 ^ n) := by
    conv_lhs => rw [← Nat.mod_add_div d (2 ^ q)]
    ring
  rw [whole,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (a := d % 2 ^ q * 2 ^ n + v) (b := 2 ^ q * 2 ^ n) (by omega)]

theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]
  simp only [bind_ok]

theorem leb_exact (bytes : Slice Std.U8) (at_ : Std.Usize) : ∃ r q, cfi.leb bytes at_ = ok (r,q) ∧
    Gives (fun a (x : Std.Usize) => x.val = a.1 ∧ q.val = a.2) (uleb bytes.val at_.val) r := by
  have top := bytes.property
  have max : 2 ^ bits = Std.Usize.max + 1 := by
    unfold bits
    rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h]
  have wide : (core.num.Usize.BITS).val = bits := by
    unfold bits
    rcases System.Platform.numBits_eq with h | h <;> simp [core.num.Usize.BITS,h]
  have both := bits_cases
  suffices go : ∀ (n j : Nat) (q r : Std.Usize) (s : Std.U32), j + n = digits → q.val = at_.val + j → bald_binary_read.Open (bytes.val.drop at_.val) j →
      r.val = bald_binary_read.value ((bytes.val.drop at_.val).take j) % 2 ^ bits → s.val = 7 * j →
      ∃ o q', cfi.leb_loop bytes q r s = ok (o,q') ∧ Gives (fun a (x : Std.Usize) => x.val = a.1 ∧ q'.val = a.2) (uleb bytes.val at_.val) o from by
    unfold cfi.leb
    exact go digits 0 at_ 0#usize 0#u32 (by omega) (by omega) ⟨Nat.zero_le _,by omega⟩ (by simp [bald_binary_read.value]) (by simp)
  intro n
  induction n with
  | zero =>
    intro j q r s whole _ o _ iss
    refine ⟨.Err (.Invalid (toStr "eh_frame: CFI LEB overflow")),q,?_,?_⟩
    · rw [cfi.leb_loop,loop.eq_def]
      have : ¬ s < core.num.Usize.BITS := by change ¬ s.val < _; rw [wide,iss]; unfold digits at whole; omega
      simp only [cfi.leb_loop.body,this,ite_false,bind_ok]
    · have := past o
      simp only [uleb]
      rw [ite_eq_left (by omega)]
      rfl
  | succ n ih =>
    intro j q r s whole isq o isr iss
    have go_ : s < core.num.Usize.BITS := by change s.val < _; rw [wide,iss]; unfold digits at whole; omega
    have len : (bytes.val.drop at_.val).length = bytes.val.length - at_.val := by simp
    by_cases room : j < (bytes.val.drop at_.val).length
    swap
    · refine ⟨.Err (.Missing (toStr "eh_frame: truncated CFI LEB")),q,?_,?_⟩
      · rw [cfi.leb_loop,loop.eq_def]
        have none_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes q = ok none := by
          simp [core.slice.Slice.get,core.slice.index.Usize.get]; omega
        simp only [cfi.leb_loop.body,go_,ite_true,none_,core.option.Option.ok_or,stops,raises,bind_ok]
      · have a := past o
        have b := List.findIdx_le_length (p := fun b : Std.U8 => decide (b.val < 128)) (xs := bytes.val.drop at_.val)
        have : (bytes.val.drop at_.val).findIdx (fun b => b.val < 128) = j := by have := o.1; omega
        simp only [uleb,this]
        rw [ite_eq_right (by omega),ite_eq_right room]
        rfl
    generalize byte : (bytes.val.drop at_.val)[j] = b
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes q = ok (some b) := by
      have : bytes.val[q.val]? = some b := by
        rw [isq,← List.getElem?_drop,List.getElem?_eq_getElem room,byte]
      simp [core.slice.Slice.get,core.slice.index.Usize.get,this]
    obtain ⟨q1,add,wadd,isq1⟩ := Straight.plusSize q 1#usize (by change q.val + 1 ≤ _; omega)
    have isq1 : q1.val = q.val + 1 := isq1
    have low : (core.convert.num.FromUsizeU8.from (b &&& 127#u8)).val = b.val % 128 := by
      rw [← bald_binary_read.low_bits]; simp
    obtain ⟨z,shl,wshl,isz⟩ := shifted (core.convert.num.FromUsizeU8.from (b &&& 127#u8)) s (by rw [← wide]; exact go_)
    rw [low,iss] at isz
    have small : bald_binary_read.value ((bytes.val.drop at_.val).take j) < 2 ^ (7 * j) := bald_binary_read.take_small _ _
    have next := bald_binary_read.value_take (bytes.val.drop at_.val) j room
    rw [byte] at next
    have joined : (r ||| z).val = bald_binary_read.value ((bytes.val.drop at_.val).take (j + 1)) % 2 ^ bits := by
      have near : 7 * j < bits := by unfold digits at whole; omega
      rw [show (128 : Nat) ^ j = 2 ^ (7 * j) by rw [Nat.pow_mul]] at next
      rw [next,UScalar.val_or,isr,isz]
      exact cut _ _ _ near small
    have ends := bald_binary_read.high_bit b
    by_cases stop : b.val < 128
    · refine ⟨.Ok (r ||| z),q1,?_,?_⟩
      · rw [cfi.leb_loop,loop.eq_def]
        simp only [cfi.leb_loop.body,go_,ite_true,get,core.option.Option.ok_or,goes,add,wadd,lift,shl,wshl,ends.mpr stop,bind_ok]
      · have at_j := found o room (by rw [byte]; exact stop)
        simp only [uleb,at_j]
        rw [ite_eq_right (by omega),ite_eq_left room]
        exact ⟨joined,by omega⟩
    · obtain ⟨s1,adds,wadds,iss1⟩ := Straight.plus32 s 7#u32 (by change s.val + 7 ≤ _; scalar_tac)
      have iss1 : s1.val = s.val + 7 := iss1
      obtain ⟨o',q',run,is⟩ := ih (j + 1) q1 (r ||| z) s1 (by omega) (by omega) (bald_binary_read.Open.next o room (by rw [byte]; omega)) joined (by omega)
      refine ⟨o',q',?_,is⟩
      rw [cfi.leb_loop,again (y := (q1,r ||| z,s1)) (by
        simp only [cfi.leb_loop.body,go_,ite_true,get,core.option.Option.ok_or,goes,add,wadd,lift,shl,wshl,mt ends.mp stop,adds,wadds,ite_false,bind_ok])]
      exact run

#print axioms leb_exact
end CfiLeb
