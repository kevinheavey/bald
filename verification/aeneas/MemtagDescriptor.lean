import StubBytes
import Aarch64Memtag

/-! One AArch64 memtag descriptor, for every address and size. -/
open Aeneas Aeneas.Std Result ControlFlow bald_aarch64_memtag
namespace MemtagDescriptor

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Bytes as numbers. -/
abbrev raw (l : List Std.U8) : List Nat := l.map (·.val)

/-- ULEB128 in the fewest digits. -/
def digits (n : Nat) : List Nat := if n < 128 then [n] else (128 + n % 128) :: digits (n / 128)
termination_by n
decreasing_by omega

/-- Read one ULEB128 number. -/
def number : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: r => if b < 128 then some (b,r) else (number r).map fun (v,t) => (b - 128 + 128 * v,t)

theorem number_digits (n : Nat) (r : List Nat) : number (digits n ++ r) = some (n,r) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split_ifs with h
    · simp [number,h]
    · rw [List.cons_append,number,ite_eq_right (by omega),ih _ (by omega)]
      simp only [Option.map,Option.some.injEq,Prod.mk.injEq,and_true]
      omega

theorem digits_length (k n : Nat) (h : n < 128 ^ (k + 1)) : (digits n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero => rw [digits,ite_eq_left (by simpa using h)]; simp
  | succ k ih =>
    rw [digits]
    split_ifs with c
    · simp
    · have : n / 128 < 128 ^ (k + 1) := by rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by omega)
      have := ih _ this
      simp; omega

theorem push (v : alloc.vec.Vec Std.U8) (x : Std.U8) (room : v.val.length < Std.Usize.max) :
    ∃ r, alloc.vec.Vec.push v x = ok r ∧ r.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x room)

theorem top : ∀ b : BitVec 8, (b ||| 128#8).toNat = 128 + b.toNat % 128 := by decide

theorem uleb_run (v : Std.U64) (b : alloc.vec.Vec Std.U8) (room : b.val.length + (digits v.val).length ≤ Std.Usize.max) :
    ∃ r, uleb v b = ok r ∧ raw r.val = raw b.val ++ digits v.val := by
  suffices ∀ n (v : Std.U64) (b : alloc.vec.Vec Std.U8), v.val = n → b.val.length + (digits v.val).length ≤ Std.Usize.max →
      ∃ w r, uleb_loop v b = ok (w,r) ∧ r.val.length < Std.Usize.max ∧ w.val < 128 ∧ raw r.val ++ [w.val] = raw b.val ++ digits v.val by
    obtain ⟨w,r,run,space,small,is⟩ := this _ v b rfl room
    obtain ⟨q,last,isq⟩ := push r (UScalar.cast .U8 w) space
    refine ⟨q,?_,?_⟩
    · rw [uleb]; refine (Straight.pass run _).trans ?_; simp only [lift,bind_ok]; exact last
    · rw [← is,isq,raw,List.map_append]
      congr 1
      simp only [List.map_cons,List.map_nil,UScalar.cast_val_eq]
      rw [show w.val % 2 ^ UScalarTy.U8.numBits = w.val from Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v b isv room
    rw [uleb_loop,loop.eq_def]
    by_cases c : v.val < 128
    · have body : uleb_loop.body v b = ok (done (v,b)) := by
        have : ¬ v ≥ 128#u64 := by simp; omega
        simp only [uleb_loop.body,this,ite_false]
      have one : digits v.val = [v.val] := by rw [digits,ite_eq_left c]
      rw [one] at room ⊢
      refine ⟨v,b,by simp only [body,bind_ok],by simp at room; omega,c,rfl⟩
    · have more : digits v.val = (128 + v.val % 128) :: digits (v.val / 128) := by rw [digits,ite_eq_right c]
      rw [more] at room ⊢
      simp only [List.length_cons] at room
      obtain ⟨q,add,isq⟩ := push b (UScalar.cast .U8 v ||| 128#u8) (by omega)
      let w : Std.U64 := ⟨v.bv >>> 7⟩
      have isw : w.val = v.val / 128 := by
        change (v.bv >>> 7).toNat = v.bv.toNat / 128
        rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have body : uleb_loop.body v b = ok (cont (w,q)) := by
        have : v ≥ 128#u64 := by simp; omega
        simp only [uleb_loop.body,this,ite_true,lift,bind_ok,add,Straight.shrU64 v 7#i32 (by decide),Straight.shr (t := .U64) v 7#i32 (by decide)]
        rfl
      obtain ⟨x,r,run,space,small,is⟩ := ih (w.val) (by omega) w q rfl (by rw [isw,isq]; simp; omega)
      refine ⟨x,r,by simp only [body,bind_ok]; exact run,space,small,?_⟩
      have head : (UScalar.cast .U8 v ||| 128#u8 : Std.U8).val = 128 + v.val % 128 := by
        change (v.bv.setWidth 8 ||| 128#8).toNat = 128 + v.bv.toNat % 128
        rw [top,BitVec.toNat_setWidth]; omega
      rw [is,isq,isw]; simp [head]

/-- An entry which the format can describe after the range which ends at `last`. -/
def One (last address size : Nat) : Prop :=
  16 < address ∧ address % 16 = 0 ∧ 0 < size ∧ size % 16 = 0 ∧ last ≤ address ∧ address + size < 2 ^ 64

/-- The bytes for a gap and a size: a number with the gap in granules over three bits for one to seven granules,
or over zero, with the granules less one in a second number. -/
def piece (gap size : Nat) : List Nat :=
  if size / 16 < 8 then digits (gap / 16 * 8 + size / 16) else digits (gap / 16 * 8) ++ digits (size / 16 - 1)

theorem piece_length (gap size : Nat) (hg : gap < 2 ^ 64) (hs : size < 2 ^ 64) : (piece gap size).length ≤ 20 := by
  have (n : Nat) (h : n < 2 ^ 64) : (digits n).length ≤ 10 := digits_length 9 n (Nat.lt_trans h (by decide))
  unfold piece
  split_ifs
  · have := this (gap / 16 * 8 + size / 16) (by omega); omega
  · have a := this (gap / 16 * 8) (by omega)
    have b := this (size / 16 - 1) (by omega)
    simp; omega

/-- Read one descriptor after the range which ends at `last`. -/
def describe (last : Nat) (l : List Nat) : Option ((Nat × Nat) × List Nat) :=
  match number l with
  | none => none
  | some (h,l) =>
    if h % 8 ≠ 0 then some ((last + h / 8 * 16,h % 8 * 16),l)
    else
      match number l with
      | none => none
      | some (n,l) => some ((last + h / 8 * 16,(n + 1) * 16),l)

theorem describe_piece (last address size : Nat) (r : List Nat) (aligned : last % 16 = 0) (h : One last address size) :
    describe last (piece (address - last) size ++ r) = some ((address,size),r) := by
  obtain ⟨_,al,pos,sl,le,_⟩ := h
  unfold piece describe
  split_ifs with c
  · simp only [number_digits]
    rw [ite_eq_left (by omega)]
    simp only [Option.some.injEq,Prod.mk.injEq,and_true]
    omega
  · simp only [List.append_assoc,number_digits]
    rw [ite_eq_right (by omega)]
    simp only [Option.some.injEq,Prod.mk.injEq,and_true]
    omega

theorem refused (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

/-- The encoder writes exactly the describable entries, and leaves the end of the last range alone when it refuses. -/
theorem descriptor (address size last : Std.U64) (bytes : alloc.vec.Vec Std.U8) (room : bytes.val.length + 20 ≤ Std.Usize.max) :
    (One last.val address.val size.val ∧ ∃ last' bytes', encode_descriptor address size last bytes = ok (.Ok (),last',bytes') ∧
      last'.val = address.val + size.val ∧ raw bytes'.val = raw bytes.val ++ piece (address.val - last.val) size.val) ∨
    (¬ One last.val address.val size.val ∧ ∃ e bytes', encode_descriptor address size last bytes = ok (.Err e,last,bytes')) := by
  have amax := address.hBounds
  have smax := size.hBounds
  have amax : address.val < 2 ^ 64 := amax
  have smax : size.val < 2 ^ 64 := smax
  have mult (x : Std.U64) : core.num.U64.is_multiple_of x 16#u64 = ok (x.val % 16 == 0) := rfl
  unfold encode_descriptor
  by_cases h1 : address.val ≤ 16
  · refine .inr ⟨fun h => by have := h.1; omega,_,_,by rw [ite_eq_left (show address ≤ 16#u64 by simpa using h1)]⟩
  rw [ite_eq_right (show ¬ address ≤ 16#u64 by simpa using h1),mult,bind_ok]
  by_cases h2 : address.val % 16 = 0
  swap
  · refine .inr ⟨fun h => h2 h.2.1,_,_,by rw [ite_eq_right (by simpa using h2)]⟩
  rw [ite_eq_left (by simpa using h2)]
  by_cases h3 : size.val = 0
  · refine .inr ⟨fun h => by have := h.2.2.1; omega,_,_,by rw [ite_eq_left (UScalar.eq_of_val_eq h3)]⟩
  rw [ite_eq_right (fun e => h3 (by rw [e]; rfl)),mult,bind_ok]
  by_cases h4 : size.val % 16 = 0
  swap
  · refine .inr ⟨fun h => h4 h.2.2.2.1,_,_,by rw [ite_eq_right (by simpa using h4)]⟩
  rw [ite_eq_left (by simpa using h4)]
  by_cases h5 : address.val < last.val
  · refine .inr ⟨fun h => by have := h.2.2.2.2.1; omega,_,_,by rw [ite_eq_left (show address < last from h5)]⟩
  rw [ite_eq_right (show ¬ address < last from h5)]
  obtain ⟨i,sub,wsub,isi⟩ := Straight.minus64 address last (by omega)
  obtain ⟨j,part,isj,_⟩ := UScalar.div_bv_spec i (y := 16#u64) (by simp)
  obtain ⟨g,grain,isg,_⟩ := UScalar.div_bv_spec size (y := 16#u64) (by simp)
  have isj : j.val = i.val / 16 := isj
  have isg : g.val = size.val / 16 := isg
  let step : Std.U64 := ⟨j.bv <<< 3⟩
  have iss : step.val = (address.val - last.val) / 16 * 8 := by
    change (j.bv <<< 3).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change j.val * 2 ^ 3 % 2 ^ 64 = _
    omega
  have shift : j <<< 3#i32 = ok step := Straight.shl (t := .U64) j 3#i32 (by decide)
  have wshift : Std.U64.wrapping_shl j (IScalar.hcast .U32 3#i32) = step := Straight.shlU64 j 3#i32 (by decide)
  have long := piece_length (address.val - last.val) size.val (by omega) smax
  have wrote : ∃ bytes', (if g < 8#u64 then do
        let i2 ← lift (step ||| g)
        uleb i2 bytes
      else do
        let bytes2 ← uleb step bytes
        let i2 ← g - 1#u64
        uleb i2 bytes2) = ok bytes' ∧
      (if g < 8#u64 then do
        let i2 ← lift (step ||| g)
        uleb i2 bytes
      else do
        let bytes2 ← uleb step bytes
        let i2 ← lift (Std.U64.wrapping_sub g 1#u64)
        uleb i2 bytes2) = ok bytes' ∧
      raw bytes'.val = raw bytes.val ++ piece (address.val - last.val) size.val := by
    unfold piece at long ⊢
    by_cases c : size.val / 16 < 8
    · have c' : g < 8#u64 := by change g.val < 8; omega
      rw [ite_eq_left c] at long ⊢
      have both : (step ||| g).val = (address.val - last.val) / 16 * 8 + size.val / 16 := by
        change step.val ||| g.val = _
        rw [iss,isg,Nat.mul_comm _ 8,Nat.two_pow_add_eq_or_of_lt (i := 3) c]
      obtain ⟨r,run,is⟩ := uleb_run (step ||| g) bytes (by rw [both]; omega)
      refine ⟨r,?_,?_,by rw [is,both]⟩ <;> simp only [c',ite_true,lift,bind_ok,run]
    · have c' : ¬ g < 8#u64 := by change ¬ g.val < 8; omega
      rw [ite_eq_right c] at long ⊢
      rw [List.length_append] at long
      obtain ⟨q,first,isq⟩ := uleb_run step bytes (by rw [iss]; omega)
      obtain ⟨k,less,wless,isk⟩ := Straight.minus64 g 1#u64 (by simp; omega)
      have isk : k.val = size.val / 16 - 1 := by rw [isk,isg]; rfl
      have len : q.val.length = bytes.val.length + (digits ((address.val - last.val) / 16 * 8)).length := by
        have := congrArg List.length isq
        simpa [iss] using this
      obtain ⟨r,run,is⟩ := uleb_run k q (by rw [isk,len]; omega)
      refine ⟨r,?_,?_,by rw [is,isq,isk,iss,List.append_assoc]⟩ <;>
        simp only [c',ite_false,lift,bind_ok,first,less,wless,run]
  obtain ⟨bytes',run,wrun,is⟩ := wrote
  simp only [sub,wsub,lift,bind_ok,part,shift,wshift,grain]
  simp only [lift,bind_ok] at run wrun
  rcases Stub.add address size with ⟨sum,over⟩ | ⟨z,sum,isz,fits⟩
  · refine .inr ⟨fun h => ?_,toStr "tagged global range overflows",bytes',?_⟩
    · have := h.2.2.2.2.2
      have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
      omega
    · first
        | refine (Straight.pass run _).trans ?_
        | refine (Straight.pass wrun _).trans ?_
      simp only [sum,core.option.Option.ok_or,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,refused]
  · have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
    refine .inl ⟨⟨by omega,h2,by omega,h4,by omega,by omega⟩,z,bytes',?_,isz,is⟩
    first
      | refine (Straight.pass run _).trans ?_
      | refine (Straight.pass wrun _).trans ?_
    simp only [sum,core.option.Option.ok_or,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms uleb_run
#print axioms describe_piece
#print axioms descriptor

end MemtagDescriptor
