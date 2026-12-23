import ArgsBuildId
import Straight

/-! The bytes of `--build-id=0x…`. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_args_build_id
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

abbrev Bytes := List Std.U8

/-- The value of a hexadecimal digit in either case. -/
def digit (b : Std.U8) : Option Std.U8 :=
  if 48 ≤ b.val ∧ b.val ≤ 57 then some ⟨b.bv - 48#8⟩
  else if 97 ≤ b.val ∧ b.val ≤ 102 then some ⟨b.bv - 97#8 + 10#8⟩
  else if 65 ≤ b.val ∧ b.val ≤ 70 then some ⟨b.bv - 65#8 + 10#8⟩ else none

def pair (high low : Std.U8) : Std.U8 := ⟨high.bv <<< 4 ||| low.bv⟩

/-- `-` and `:`, which GNU ld skips between whole bytes. -/
def separator (b : Std.U8) : Bool := b = 45#u8 || b = 58#u8

/-- GNU ld's digits: pairs, with separators around them. -/
def gnuHex : Bytes → Option Bytes
  | [] => some []
  | [a] => if separator a then some [] else none
  | a :: b :: rest => if separator a then gnuHex (b :: rest) else do
      let high ← digit a
      let low ← digit b
      let bytes ← gnuHex rest
      some (pair high low :: bytes)

/-- LLD's digits: pairs, and perhaps a last digit alone. -/
def lldHex : Bytes → Option Bytes
  | [] => some []
  | [a] => do let last ← digit a; some [last]
  | a :: b :: rest => do
      let high ← digit a
      let low ← digit b
      let bytes ← lldHex rest
      some (pair high low :: bytes)

/-- What remains to be read after a digit that may be waiting. -/
private def tail (lld : Bool) : Option Std.U8 → Bytes → Option Bytes
  | none, [] => some []
  | some h, [] => if lld then some [h] else none
  | none, b :: l => if !lld && separator b then tail lld none l else (digit b).bind fun v => tail lld (some v) l
  | some h, b :: l => (digit b).bind fun v => (tail lld none l).map (pair h v :: ·)

private theorem tail_lld (l : Bytes) : tail true none l = lldHex l := by
  induction l using lldHex.induct with
  | case1 => rfl
  | case2 a => cases h : digit a <;> simp [tail,lldHex,h]
  | case3 a b rest ih => cases h : digit a <;> cases h' : digit b <;> simp [tail,lldHex,h,h',ih,Option.map_eq_bind,Function.comp_def]

private theorem tail_gnu (l : Bytes) : tail false none l = gnuHex l := by
  induction l using gnuHex.induct with
  | case1 => rfl
  | case2 a s => simp [tail,gnuHex,s]
  | case3 a s => cases h : digit a <;> simp [tail,gnuHex,s,h]
  | case4 a b rest s ih => rw [tail,gnuHex]; simp [s,ih]
  | case5 a b rest s ih => cases h : digit a <;> cases h' : digit b <;> simp [tail,gnuHex,s,h,h',ih,Option.map_eq_bind,Function.comp_def]

private theorem read (lld : Bool) (s : Slice Std.U8) (i : Nat) (bytes : alloc.vec.Vec Std.U8) (high : Option Std.U8)
    (inside : i < s.val.length) : hex_bytes_loop.body lld ⟨s,i⟩ bytes high =
      if (!lld && high.isNone && separator s.val[i]) = true then ok (cont (⟨s,i + 1⟩,bytes,high))
      else match digit s.val[i] with
        | none => ok (done none)
        | some v => match high with
          | none => ok (cont (⟨s,i + 1⟩,bytes,some v))
          | some first => alloc.vec.Vec.push bytes (pair first v) >>= fun bytes => ok (cont (⟨s,i + 1⟩,bytes,none)) := by
  have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Std.U8) = ok (some s.val[i],⟨s,i + 1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,inside]
    rfl
  generalize s.val[i] = b at *
  have join (first v : Std.U8) : (⟨first.bv <<< (4#i32 : Std.I32).toNat⟩ : Std.U8) ||| v = pair first v := rfl
  have shift (first : Std.U8) : first <<< 4#i32 = ok ⟨first.bv <<< (4#i32 : Std.I32).toNat⟩ := Straight.shl _ _ (by decide)
  have shift' (first : Std.U8) : Std.U8.wrapping_shl first (IScalar.hcast .U32 4#i32) = ⟨first.bv <<< (4#i32 : Std.I32).toNat⟩ := rfl
  have ten (k : Std.U8) (g : k ≤ b) (e : b.val ≤ k.val + 5) : (⟨b.bv - k.bv⟩ : Std.U8) + 10#u8 = ok ⟨b.bv - k.bv + 10#8⟩ := by
    refine Straight.add _ _ ?_
    have : (10#u8 : Std.U8).val = 10 := rfl
    have : UScalar.max .U8 = 255 := by simp [UScalar.max,U8.max_eq]
    have : (⟨b.bv - k.bv⟩ : Std.U8).val ≤ 5 := by
      change (b.bv - k.bv).toNat ≤ 5
      have : b.bv.toNat = b.val := rfl
      have : k.bv.toNat = k.val := rfl
      have : k.val ≤ b.val := g
      have := b.bv.isLt
      simp only [BitVec.toNat_sub]
      change (2 ^ 8 - _ + _) % 2 ^ 8 ≤ 5
      change _ < 2 ^ 8 at this
      omega
    omega
  have minus (k : Std.U8) (g : k ≤ b) : b - k = ok ⟨b.bv - k.bv⟩ := Straight.sub _ _ g
  have plus' (a k : Std.U8) : Std.U8.wrapping_add a k = ⟨a.bv + k.bv⟩ := rfl
  have minus' (a k : Std.U8) : Std.U8.wrapping_sub a k = ⟨a.bv - k.bv⟩ := rfl
  have sorted : (!lld && high.isNone && separator b) = true ↔ lld = false ∧ high = none ∧ (b = 45#u8 ∨ b = 58#u8) := by
    cases lld <;> cases high <;> simp [separator]
  simp only [hex_bytes_loop.body,next,bind_ok,bind_tc_ok,uncurry,sorted,core.option.Option.is_none]
  have k48 : (48#u8 : Std.U8).bv = 48#8 := rfl
  have k97 : (97#u8 : Std.U8).bv = 97#8 := rfl
  have k65 : (65#u8 : Std.U8).bv = 65#8 := rfl
  have k10 : (10#u8 : Std.U8).bv = 10#8 := rfl
  by_cases dec : 48 ≤ b.val ∧ b.val ≤ 57
  · have value : digit b = some ⟨b.bv - 48#8⟩ := by simp [digit,dec]
    have h1 : 48#u8 ≤ b := dec.1
    have h2 : b ≤ 57#u8 := dec.2
    have h3 : b ≠ 45#u8 := by scalar_tac
    have h4 : b ≠ 58#u8 := by scalar_tac
    cases lld <;> cases high <;> simp [value,h1,h2,h3,h4,minus,minus',shift,shift',k48,lift] <;> rfl
  by_cases low : 97 ≤ b.val ∧ b.val ≤ 102
  · have value : digit b = some ⟨b.bv - 97#8 + 10#8⟩ := by simp [digit,dec,low]
    have h0 : 48#u8 ≤ b := by scalar_tac
    have h0' : ¬ b ≤ 57#u8 := by scalar_tac
    have h1 : 97#u8 ≤ b := low.1
    have h2 : b ≤ 102#u8 := low.2
    have h3 : b ≠ 45#u8 := by scalar_tac
    have h4 : b ≠ 58#u8 := by scalar_tac
    have sum : (⟨b.bv - 97#8⟩ : Std.U8) + 10#u8 = ok ⟨b.bv - 97#8 + 10#8⟩ := ten 97#u8 h1 low.2
    cases lld <;> cases high <;> simp [value,h0,h0',h1,h2,h3,h4,minus,minus',plus',sum,shift,shift',k97,k10,lift] <;> rfl
  by_cases up : 65 ≤ b.val ∧ b.val ≤ 70
  · have value : digit b = some ⟨b.bv - 65#8 + 10#8⟩ := by simp [digit,dec,low,up]
    have h0 : 48#u8 ≤ b := by scalar_tac
    have h0' : ¬ b ≤ 57#u8 := by scalar_tac
    have h1 : ¬ 97#u8 ≤ b := by scalar_tac
    have h1' : 65#u8 ≤ b := up.1
    have h2 : b ≤ 70#u8 := up.2
    have h3 : b ≠ 45#u8 := by scalar_tac
    have h4 : b ≠ 58#u8 := by scalar_tac
    have sum : (⟨b.bv - 65#8⟩ : Std.U8) + 10#u8 = ok ⟨b.bv - 65#8 + 10#8⟩ := ten 65#u8 h1' up.2
    cases lld <;> cases high <;> simp [value,h0,h0',h1,h1',h2,h3,h4,minus,minus',plus',sum,shift,shift',k65,k10,lift] <;> rfl
  have value : digit b = none := by simp [digit,dec,low,up]
  have fail (β : Type) (x y z w : Result β) : (if 48#u8 ≤ b then if b ≤ 57#u8 then x else if 97#u8 ≤ b then if b ≤ 102#u8 then y else
      if 65#u8 ≤ b then if b ≤ 70#u8 then z else w else w else if 65#u8 ≤ b then if b ≤ 70#u8 then z else w else w
      else if 97#u8 ≤ b then if b ≤ 102#u8 then y else if 65#u8 ≤ b then if b ≤ 70#u8 then z else w else w
      else if 65#u8 ≤ b then if b ≤ 70#u8 then z else w else w) = w := by
    split_ifs <;> first | rfl | (exfalso; scalar_tac)
  cases lld <;> cases high <;> simp only [value,fail,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,false_and,true_and,and_false] <;>
    split_ifs <;> simp_all

/-- GNU ld leaves no build ID when there is not one byte. -/
private def ending (lld : Bool) (bytes : Bytes) : Option Bytes := if !lld && bytes = [] then none else some bytes

private theorem finished (lld : Bool) (s : Slice Std.U8) (i : Nat) (bytes : alloc.vec.Vec Std.U8) (high : Option Std.U8)
    (past : ¬ i < s.val.length) (room : bytes.val.length + (if high.isSome then 1 else 0) ≤ Usize.max) :
    ∃ r, hex_bytes_loop ⟨s,i⟩ lld bytes high = ok r ∧
      r.map (·.val) = (tail lld high (s.val.drop i)).bind fun more => ending lld (bytes.val ++ more) := by
  unfold hex_bytes_loop
  rw [loop.eq_def]
  have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Std.U8) = ok (none,⟨s,i⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,past]
  simp only [hex_bytes_loop.body,next,bind_ok,bind_tc_ok,uncurry,List.drop_eq_nil_of_le (Nat.le_of_not_lt past)]
  cases high with
  | none =>
    cases lld
    · cases e : bytes.val <;> simp [alloc.vec.Vec.is_empty,tail,ending,e]
    · simp [tail,ending]
  | some last =>
    cases lld
    · simp [tail]
    · obtain ⟨v,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec bytes last (by simp at room; scalar_tac))
      simp [run,tail,ending,is]

private theorem reads (lld : Bool) (s : Slice Std.U8) : ∀ n i (bytes : alloc.vec.Vec Std.U8) (high : Option Std.U8),
    s.val.length - i ≤ n → bytes.val.length + (s.val.length - i) + (if high.isSome then 1 else 0) ≤ Usize.max →
    ∃ r, hex_bytes_loop ⟨s,i⟩ lld bytes high = ok r ∧
      r.map (·.val) = (tail lld high (s.val.drop i)).bind fun more => ending lld (bytes.val ++ more) := by
  intro n
  induction n with
  | zero => exact fun i bytes high enough room => finished lld s i bytes high (by omega) (by omega)
  | succ n ih =>
    intro i bytes high enough room
    by_cases inside : i < s.val.length
    case neg => exact finished lld s i bytes high inside (by omega)
    have rest := ih (i + 1)
    unfold hex_bytes_loop at rest ⊢
    rw [loop.eq_def,List.drop_eq_getElem_cons inside]
    simp only [read lld s i bytes high inside]
    generalize s.val[i] = b
    cases high with
    | none =>
      obtain sep | sep := Bool.eq_false_or_eq_true (!lld && separator b)
      · obtain ⟨r,run,is⟩ := rest bytes none (by omega) (by simp at room ⊢; omega)
        exact ⟨r,by simpa [sep] using run,by rw [is]; simp [tail,sep]⟩
      · cases value : digit b with
        | none => exact ⟨none,by simp [sep],by simp [tail,sep,value]⟩
        | some v =>
          obtain ⟨r,run,is⟩ := rest bytes (some v) (by omega) (by simp at room ⊢; omega)
          exact ⟨r,by simpa [sep] using run,by rw [is]; simp [tail,sep,value]⟩
    | some first =>
      cases value : digit b with
      | none => exact ⟨none,by simp,by simp [tail,value]⟩
      | some v =>
        obtain ⟨more,push,pushed⟩ := Straight.result (alloc.vec.Vec.push_spec bytes (pair first v) (by simp at room; scalar_tac))
        obtain ⟨r,run,is⟩ := rest more none (by omega) (by simp [pushed] at room ⊢; omega)
        refine ⟨r,by simpa [push] using run,?_⟩
        rw [is,pushed]
        cases more : tail lld none (s.val.drop (i + 1)) <;> simp [tail,value,more]

private theorem all (digits : Slice Std.U8) (lld : Bool) :
    ∃ r, hex_bytes digits lld = ok r ∧ r.map (·.val) = (tail lld none digits.val).bind (ending lld) := by
  obtain ⟨r,run,is⟩ := reads lld digits _ 0 (alloc.vec.Vec.new Std.U8) none (Nat.le_refl _) (by simp)
  refine ⟨r,?_,by simpa using is⟩
  simpa [hex_bytes,core.num.Usize.div_ceil,UScalar.div_ceil,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,
    alloc.vec.Vec.with_capacity] using run

/-- GNU ld reads pairs of digits, with `-` and `:` anywhere between them, and wants at least one byte. -/
theorem gnu_hex (digits : Slice Std.U8) : ∃ r, hex_bytes digits false = ok r ∧
    r.map (·.val) = (gnuHex digits.val).filter (· ≠ []) := by
  obtain ⟨r,run,is⟩ := all digits false
  refine ⟨r,run,is.trans ?_⟩
  rw [tail_gnu]
  cases gnuHex digits.val <;> simp [ending,Option.filter]

/-- LLD reads pairs of digits, of which the last may lack its second. -/
theorem lld_hex (digits : Slice Std.U8) : ∃ r, hex_bytes digits true = ok r ∧ r.map (·.val) = lldHex digits.val := by
  obtain ⟨r,run,is⟩ := all digits true
  refine ⟨r,run,is.trans ?_⟩
  rw [tail_lld]
  cases lldHex digits.val <;> simp [ending]

#print axioms gnu_hex
#print axioms lld_hex
end bald_args_build_id
