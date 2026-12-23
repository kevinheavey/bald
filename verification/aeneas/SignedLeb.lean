import Straight
import BinaryWrite
import Aeneas.Std.IteratorPartition

/-! Signed LEB128: the encoding decodes to the value, ends where it should
and is the shortest one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_binary_write
namespace SignedLeb
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Buffer := alloc.vec.Vec Std.U8

/-- Every byte but the last has the continuation bit. -/
def Continued (bs : List Std.U8) : Prop :=
  ∀ i (h : i < bs.length), 128 ≤ bs[i].val ↔ i + 1 < bs.length

/-- Seven bits per byte, and the last byte's bit 6 is the sign. -/
def decode : List Std.U8 → Int
  | [] => 0
  | [b] => if b.val < 64 then b.val else b.val - 128
  | b :: c :: bs => (b.val % 128 : Nat) + 128 * decode (c :: bs)

def last (v : Int) : Std.U8 := ⟨BitVec.ofNat 8 (v % 128).toNat⟩
def more (v : Int) : Std.U8 := ⟨BitVec.ofNat 8 ((v % 128).toNat + 128)⟩

theorem last_val (v : Int) : (last v).val = (v % 128).toNat :=
  Nat.mod_eq_of_lt (show _ < 256 by omega)

theorem more_val (v : Int) : (more v).val = (v % 128).toNat + 128 :=
  Nat.mod_eq_of_lt (show _ < 256 by omega)

def encode (v : Int) : List Std.U8 :=
  if -64 ≤ v ∧ v < 64 then [last v] else more v :: encode (v / 128)
termination_by v.natAbs
decreasing_by omega

private theorem nonempty (v : Int) : ∃ b bs, encode v = b :: bs := by
  rw [encode]
  split <;> exact ⟨_,_,rfl⟩

private theorem decoded (v : Int) : decode (encode v) = v := by
  rw [encode]
  split
  · rw [decode,last_val]
    split <;> omega
  · have ih := decoded (v / 128)
    obtain ⟨b,bs,e⟩ := nonempty (v / 128)
    rw [e] at ih ⊢
    rw [decode,ih,more_val]
    omega
termination_by v.natAbs
decreasing_by omega

private theorem continued (v : Int) : Continued (encode v) := by
  rw [encode]
  split
  · intro i h
    obtain rfl : i = 0 := by simpa using h
    simp only [List.getElem_cons_zero,last_val,List.length_singleton]
    omega
  · have ih := continued (v / 128)
    obtain ⟨b,bs,e⟩ := nonempty (v / 128)
    intro i h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero,more_val,e,List.length_cons]
      omega
    | succ i =>
      simp only [List.length_cons] at h
      have := ih i (by omega)
      simp only [List.getElem_cons_succ,List.length_cons]
      omega
termination_by v.natAbs
decreasing_by omega

theorem shortest (v : Int) (k : Nat) :
    (encode v).length ≤ k + 1 ↔ -2 ^ (7 * k + 6) ≤ v ∧ v < 2 ^ (7 * k + 6) := by
  have pos : (0 : Int) < 2 ^ (7 * k) := Int.pow_pos (by decide)
  have split6 : (2 : Int) ^ (7 * k + 6) = 2 ^ (7 * k) * 64 := Int.pow_add ..
  rw [encode]
  split
  · simp only [List.length_singleton]
    omega
  · cases k with
    | zero =>
      obtain ⟨b,bs,e⟩ := nonempty (v / 128)
      simp only [e,List.length_cons]
      omega
    | succ k =>
      have ih := shortest (v / 128) k
      have split7 : (2 : Int) ^ (7 * (k + 1) + 6) = 2 ^ (7 * k + 6) * 128 := Int.pow_add (2 : Int) (7 * k + 6) 7
      rw [List.length_cons,Nat.succ_le_succ_iff,ih,split7]
      generalize (2 : Int) ^ (7 * k + 6) = p
      omega
termination_by v.natAbs
decreasing_by omega

private theorem inside (a b v : Std.I64) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      { start := a, «end» := b } v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  have le : core.cmp.impls.PartialOrdI64.le a v = decide (a.val ≤ v.val) := rfl
  have lt : core.cmp.impls.PartialOrdI64.lt v b = decide (v.val < b.val) := rfl
  by_cases h : a.val ≤ v.val <;> simp [core.ops.range.Range.contains,le,lt,h]

private theorem mask : ∀ b : BitVec 8, (b ||| 128#8).toNat = b.toNat % 128 + 128 ∧ (b &&& 127#8).toNat = b.toNat % 128 := by
  decide

private theorem low_byte (v : Std.I64) : (IScalar.hcast .U8 v).val = (v.val % 256).toNat := by
  rw [IScalar.hcast_val_eq]
  rfl

private theorem marked (v : Std.I64) : IScalar.hcast .U8 v ||| 128#u8 = more v.val := by
  apply UScalar.eq_of_val_eq
  rw [more_val]
  refine (mask (IScalar.hcast .U8 v).bv).1.trans ?_
  change (IScalar.hcast .U8 v).val % 128 + 128 = _
  rw [low_byte]
  omega

private theorem ended (v : Std.I64) : IScalar.hcast .U8 v &&& 127#u8 = last v.val := by
  apply UScalar.eq_of_val_eq
  rw [last_val]
  refine (mask (IScalar.hcast .U8 v).bv).2.trans ?_
  change (IScalar.hcast .U8 v).val % 128 = _
  rw [low_byte]
  omega

private theorem shifted (v : Std.I64) (n : Nat) : (⟨v.bv.sshiftRight n⟩ : Std.I64).val = v.val / 2 ^ n := by
  change (v.bv.sshiftRight n).toInt = _
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]
  rfl

private theorem two (out : Buffer) (a b : Std.U8) (room : out.val.length + 2 ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.make 2#usize [a,b]).to_slice = ok w ∧
      w.val = out.val ++ [a,b] :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec _ _ _ (fun _ _ => rfl) room)

private theorem encode_more (v : Int) (h : ¬ (-64 ≤ v ∧ v < 64)) : encode v = more v :: encode (v / 128) := by
  rw [encode,ite_eq_right h]

private theorem pending (v : Std.I64) (out : Buffer) (room : out.val.length + (encode v.val).length ≤ Std.Usize.max) :
    ∃ w r, write_sleb128_loop out v = ok (w,r) ∧ (-8192 ≤ r.val ∧ r.val < 8192) ∧
      w.val ++ encode r.val = out.val ++ encode v.val := by
  rw [write_sleb128_loop,loop.eq_def]
  by_cases small : -8192 ≤ v.val ∧ v.val < 8192
  · refine ⟨out,v,?_,small,rfl⟩
    have yes : decide (((-8192)#i64 : Std.I64).val ≤ v.val ∧ v.val < (8192#i64).val) = true := decide_eq_true small
    simp only [write_sleb128_loop.body,inside,bind_ok,yes,ite_true]
  · have no : decide (((-8192)#i64 : Std.I64).val ≤ v.val ∧ v.val < (8192#i64).val) = false := decide_eq_false small
    have e : encode v.val = more v.val :: more (v.val / 128) :: encode (v.val / 16384) := by
      rw [encode_more _ (by omega),encode_more _ (by omega),Int.ediv_ediv_of_nonneg (by decide)]
      rfl
    have s7 : (⟨v.bv.sshiftRight (7#i32 : Std.I32).toNat⟩ : Std.I64).val = v.val / 128 := shifted v 7
    have s14 : (⟨v.bv.sshiftRight 14⟩ : Std.I64).val = v.val / 16384 := shifted v 14
    rw [e,List.length_cons,List.length_cons] at room
    obtain ⟨u,add,data⟩ := two out (more v.val) (more (v.val / 128)) (by omega)
    obtain ⟨w,r,next,lo,eq⟩ := pending ⟨v.bv.sshiftRight 14⟩ u (by
      rw [s14,data,List.length_append]
      simp only [List.length_cons,List.length_nil]
      omega)
    refine ⟨w,r,?_,lo,?_⟩
    · have body : write_sleb128_loop.body out v = ok (cont (u,⟨v.bv.sshiftRight 14⟩)) := by
        simp only [write_sleb128_loop.body,inside,bind_ok,no,Bool.false_eq_true,ite_false]
        straight [marked,s7,add]
      simp only [body,bind_ok]
      exact next
    · rw [eq,s14,data,e,List.append_assoc]
      rfl
termination_by v.val.natAbs
decreasing_by
  rw [s14]
  omega

theorem write_sleb128_encodes (out : Buffer) (v : Std.I64)
    (room : out.val.length + (encode v.val).length ≤ Std.Usize.max) :
    ∃ r, write_sleb128 out v = ok r ∧ r.val = out.val ++ encode v.val := by
  obtain ⟨w,r,run,small,eq⟩ := pending v out room
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  suffices ∃ z, write_sleb128 out v = ok z ∧ z.val = w.val ++ encode r.val by
    obtain ⟨z,done,data⟩ := this
    exact ⟨z,done,data.trans eq⟩
  simp only [write_sleb128,run,bind_ok,uncurry,inside]
  by_cases one : -64 ≤ r.val ∧ r.val < 64
  · have yes : decide (((-64)#i64 : Std.I64).val ≤ r.val ∧ r.val < (64#i64).val) = true := decide_eq_true one
    have e : encode r.val = [last r.val] := by rw [encode,ite_eq_left one]
    rw [e,List.length_singleton] at len
    obtain ⟨z,push,data⟩ := Straight.result (alloc.vec.Vec.push_spec w (last r.val) (by omega))
    refine ⟨z,?_,by rw [data,e]⟩
    simp only [yes,ite_true]
    straight [ended,push]
  · have no : decide (((-64)#i64 : Std.I64).val ≤ r.val ∧ r.val < (64#i64).val) = false := decide_eq_false one
    have e : encode r.val = [more r.val,last (r.val / 128)] := by
      rw [encode_more _ one,encode,ite_eq_left (by omega)]
    have s7 : (⟨r.bv.sshiftRight (7#i32 : Std.I32).toNat⟩ : Std.I64).val = r.val / 128 := shifted r 7
    rw [e,List.length_cons,List.length_singleton] at len
    obtain ⟨z,add,data⟩ := two w (more r.val) (last (r.val / 128)) (by omega)
    refine ⟨z,?_,by rw [data,e]⟩
    simp only [no,Bool.false_eq_true,ite_false]
    straight [marked,ended,s7,add]

/-- The bytes appended decode to the value, and `k + 1` bytes hold them
exactly when `7k + 7` bits hold the value. So they are the shortest. -/
theorem write_sleb128_shortest (out : Buffer) (v : Std.I64) (room : out.val.length + 10 ≤ Std.Usize.max) :
    ∃ r bs, write_sleb128 out v = ok r ∧ r.val = out.val ++ bs ∧ Continued bs ∧ decode bs = v.val ∧
      ∀ k, bs.length ≤ k + 1 ↔ -2 ^ (7 * k + 6) ≤ v.val ∧ v.val < 2 ^ (7 * k + 6) := by
  have ten : (encode v.val).length ≤ 10 := (shortest v.val 9).mpr (by
    have := v.hBounds
    simp at this
    omega)
  obtain ⟨r,done,data⟩ := write_sleb128_encodes out v (by omega)
  exact ⟨r,encode v.val,done,data,continued _,decoded _,shortest _⟩

#print axioms write_sleb128_encodes
#print axioms write_sleb128_shortest

end SignedLeb
