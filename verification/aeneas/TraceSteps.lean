import TraceRead
import SystemLinkTraces

/-! Bald finds the end of a function's steps where the reader of the claim does. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead
namespace TraceSteps
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- A loop that returns either stops in this round or goes on. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (ran : loop body x = ok y) :
    body x = ok (.done y) ∨ ∃ z, body x = ok (.cont z) ∧ loop body z = ok y := by
  rw [loop.eq_def] at ran
  obtain ⟨c,one,rest⟩ := bound ran
  cases c with
  | done z => cases ok_inj rest; exact .inl one
  | cont z => exact .inr ⟨z,one,rest⟩

/-- A range before one of its numbers, and at its end. -/
theorem more32 (a b : Std.U32) (h : a.val < b.val) :
    ∃ n : Std.U32, n.val = a.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨a,b⟩ = ok (some a,⟨n,b⟩) := by
  have small : a.val < Std.U32.max := Nat.lt_of_lt_of_le h (by scalar_tac)
  let n := UScalar.ofNatCore (ty := .U32) (a.val + 1) (Nat.lt_of_le_of_lt h b.bv.isLt)
  have val : n.val = a.val + 1 := rfl
  refine ⟨n,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

theorem last32 (a b : Std.U32) (h : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨a,b⟩ = ok (none,⟨a,b⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,h]

/-- The size of the distance in front of each step. -/
theorem width_ok {info : Std.U8} {w : Std.Usize} (ran : address_size info = ok (some w)) :
    (info.val % 16 = 0 ∧ w.val = 1) ∨ (info.val % 16 = 1 ∧ w.val = 2) ∨ (info.val % 16 = 2 ∧ w.val = 4) := by
  unfold address_size at ran
  simp only [lift,bind_ok] at ran
  have low : (info &&& 15#u8).val = info.val % 16 := by
    simp only [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  split at ran
  · rename_i eq; cases Option.some.inj (ok_inj ran); exact .inl ⟨by rw [← low,eq]; rfl,rfl⟩
  · rename_i eq; cases Option.some.inj (ok_inj ran); exact .inr (.inl ⟨by rw [← low,eq]; rfl,rfl⟩)
  · rename_i eq; cases Option.some.inj (ok_inj ran); exact .inr (.inr ⟨by rw [← low,eq]; rfl,rfl⟩)
  · cases ok_inj ran

theorem shrU8 (x : Std.U8) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 8) :
    Std.U8.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv >>> s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.ushiftRight _ = _
  refine congrArg x.bv.ushiftRight ?_
  change (IScalar.hcast .U32 s).val % 8 = _
  have hi : s.val < 2^32 := by scalar_tac
  rw [IScalar.hcast_val_eq,show (2 : Int)^UScalarTy.U32.numBits = 2^32 from rfl,Int.emod_eq_of_lt h.1 hi]
  exact Nat.mod_eq_of_lt h.2

/-- The width of a step's offsets. -/
theorem sizeByte (k : Std.U8) (h : k.val < 4) : ∃ z : Std.Usize, 1#usize <<< k = ok z ∧
    Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 k) = z ∧ z.val = 2^k.val := by
  have wide : k.val < UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega
  refine ⟨⟨(1#usize).bv <<< k.val⟩,?_,?_,?_⟩
  · show UScalar.shiftLeft _ _ = _
    unfold UScalar.shiftLeft; rw [ite_eq_left wide]; rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    refine congrArg (1#usize).bv.shiftLeft ?_
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (show k.val < _ by simp only [UScalarTy.numBits]; omega),Nat.mod_eq_of_lt wide]
  · have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases this with e | e | e | e <;> rw [e] <;> show (BitVec.shiftLeft _ _).toNat = _ <;>
      rcases System.Platform.numBits_eq with p | p <;>
      simp [BitVec.toNat_ofNat,p]

/-- The parts of a step's byte. -/
theorem parts (v : Std.U8) : ((⟨v.bv >>> 5⟩ : Std.U8) &&& 3#u8).val = v.val/32%4 ∧ ((⟨v.bv >>> 1⟩ : Std.U8) &&& 15#u8).val = v.val/2%16 := by
  constructor
  · simp only [UScalar.val_and]
    rw [show (3#u8 : Std.U8).val = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    show (v.bv >>> 5).toNat % 4 = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  · simp only [UScalar.val_and]
    rw [show (15#u8 : Std.U8).val = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    show (v.bv >>> 1).toNat % 16 = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

/-- One step: it lies in the section, and the next one follows it. -/
theorem step_ok {rows : Reader} {w at_ : Std.Usize} {a b : Std.U32} (h : a.val < b.val)
    (narrow : w.val ≤ 4) (room : (file rows).size + 2^35 ≤ Std.Usize.max) {c : ControlFlow (core.ops.range.Range Std.U32 × Std.Usize) (core.result.Result Std.Usize String)}
    (inside : at_.val ≤ (file rows).size + 2^34)
    (ran : rows_end_loop.body rows rows.big_endian w ⟨a,b⟩ at_ = ok c) :
    (∃ e, c = .done (.Err e)) ∨ ∃ (n : Std.U32) (z : Std.Usize), n.val = a.val+1 ∧ c = .cont (⟨n,b⟩,z) ∧
      at_.val+w.val < (file rows).size ∧
      Relr.Elf.bytes (file rows) (at_.val+w.val)/32%4 ≠ 3 ∧
      z.val = at_.val+w.val+1+Relr.Elf.bytes (file rows) (at_.val+w.val)/2%16*2^(Relr.Elf.bytes (file rows) (at_.val+w.val)/32%4) := by
  obtain ⟨n,nval,next⟩ := more32 a b h
  obtain ⟨i,sum,wraps,iv⟩ := Straight.plusSize at_ w (by omega)
  unfold rows_end_loop.body at ran
  simp only [next,sum,wraps,lift,bind_ok] at ran
  obtain ⟨r,got,ran⟩ := bound ran
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ran
    obtain ⟨r,from_,ran⟩ := bound ran
    cases r with
    | Ok x => exact absurd from_ residual_err
    | Err e => exact .inl ⟨e,(ok_inj ran).symm⟩
  | Ok v =>
    obtain ⟨fit,val⟩ := u8_ok (r := rows) (by omega) got
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ran
    simp (disch := decide) only [Straight.shr,shrU8,bind_ok] at ran
    obtain ⟨kv,ov⟩ := parts v
    change (match (⟨v.bv >>> 5⟩ : Std.U8) &&& 3#u8 with | 3#uscalar => _ | _ => _) = _ at ran
    split at ran
    · obtain ⟨e,_,ran⟩ := bound ran
      exact .inl ⟨e,(ok_inj ran).symm⟩
    · rename_i differs
      have least : v.val/32%4 ≠ 3 := fun is => differs (UScalar.eq_of_val_eq (by rw [kv,is]; rfl))
      have small : v.val/32%4 < 4 := Nat.mod_lt _ (by decide)
      obtain ⟨s,shifted,around,sv⟩ := sizeByte _ (by rw [kv]; exact small)
      rw [kv] at sv
      have most : 2^(v.val/32%4) ≤ 4 := by
        have : v.val/32%4 = 0 ∨ v.val/32%4 = 1 ∨ v.val/32%4 = 2 := by omega
        rcases this with e | e | e <;> rw [e] <;> decide
      have few : v.val/2%16 ≤ 15 := by omega
      have product : v.val/2%16*2^(v.val/32%4) ≤ 60 := Nat.mul_le_mul few most
      obtain ⟨i2,s2,w2,v2⟩ := Straight.plusSize w 1#usize (by scalar_tac)
      let o : Std.Usize := core.convert.num.FromUsizeU8.from ((⟨v.bv >>> 1⟩ : Std.U8) &&& 15#u8)
      have oval : o.val = v.val/2%16 := by rw [← ov]; simp [o]
      obtain ⟨i6,s6,w6,v6⟩ := Straight.timesSize o s (by rw [oval,sv]; scalar_tac)
      rw [oval,sv] at v6
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨i7,s7,w7,v7⟩ := Straight.plusSize i2 i6 (by omega)
      obtain ⟨z,s8,w8,v8⟩ := Straight.plusSize at_ i7 (by omega)
      have shifted' : 1#usize <<< ((⟨v.bv >>> Std.I32.toNat 5#i32⟩ : Std.U8) &&& 3#u8) = ok s := shifted
      have around' : Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 ((⟨v.bv >>> Std.I32.toNat 5#i32⟩ : Std.U8) &&& 3#u8)) = s := around
      have w6' : Std.Usize.wrapping_mul (core.convert.num.FromUsizeU8.from ((⟨v.bv >>> Std.I32.toNat 1#i32⟩ : Std.U8) &&& 15#u8)) s = i6 := w6
      have s6' : core.convert.num.FromUsizeU8.from ((⟨v.bv >>> Std.I32.toNat 1#i32⟩ : Std.U8) &&& 15#u8) * s = ok i6 := s6
      simp only [shifted',around',bind_ok,s2,w2,s6',w6',s7,w7,s8,w8] at ran
      rw [iv] at val fit
      refine .inr ⟨n,z,nval,(ok_inj ran).symm,by omega,by rw [← val]; exact least,?_⟩
      rw [← val]; omega

/-- All steps from one on. -/
theorem steps_ok {rows : Reader} {w : Std.Usize} (narrow : w.val ≤ 4)
    (room : (file rows).size + 2^35 ≤ Std.Usize.max) {stop : Nat} {e : Std.Usize} (before : e.val ≤ stop) {b : Std.U32} :
    ∀ (n : Nat) (a : Std.U32) (at_ : Std.Usize), b.val = a.val+n → at_.val ≤ (file rows).size + 2^34 →
      loop (fun (x : core.ops.range.Range Std.U32 × Std.Usize) => rows_end_loop.body rows rows.big_endian w x.1 x.2) (⟨a,b⟩,at_) = ok (.Ok e) →
      at_.val ≤ e.val ∧ SystemLink.Traces.stepsEnd (file rows) w.val stop n at_.val = some e.val := by
  intro n
  induction n with
  | zero =>
    intro a at_ count near ran
    have body : rows_end_loop.body rows rows.big_endian w ⟨a,b⟩ at_ = ok (.done (.Ok at_)) := by
      unfold rows_end_loop.body; simp only [last32 a b (by omega),bind_ok]; rfl
    rw [LoopRounds.last body] at ran
    cases core.result.Result.Ok.inj (ok_inj ran)
    exact ⟨Nat.le_refl _,by simp [SystemLink.Traces.stepsEnd,before]⟩
  | succ n more =>
    intro a at_ count near ran
    rcases round ran with body | ⟨⟨it,z⟩,body,rest⟩
    · rcases step_ok (by omega) narrow (by omega) near body with ⟨_,no⟩ | ⟨_,_,_,no,_⟩ <;> cases no
    · rcases step_ok (by omega) narrow (by omega) near body with ⟨_,no⟩ | ⟨m,z',next,is,inside,known,onto⟩
      · cases no
      cases is
      have small : Relr.Elf.bytes (file rows) (at_.val+w.val)/2%16*2^(Relr.Elf.bytes (file rows) (at_.val+w.val)/32%4) ≤ 60 := by
        have : Relr.Elf.bytes (file rows) (at_.val+w.val)/32%4 = 0 ∨ Relr.Elf.bytes (file rows) (at_.val+w.val)/32%4 = 1 ∨
          Relr.Elf.bytes (file rows) (at_.val+w.val)/32%4 = 2 := by omega
        rcases this with e | e | e <;> rw [e] <;> omega
      obtain ⟨up,same⟩ := more m z (by omega) (by omega) rest
      refine ⟨by omega,?_⟩
      have ahead : at_.val+w.val < stop := by omega
      simp only [SystemLink.Traces.stepsEnd,ahead,known,bne_iff_ne,ne_eq,not_false_eq_true,guard,ite_true]
      rw [← onto]; exact same

/-- The steps of one function end where the claim's reader finds their end, if that lies in the table. -/
theorem rows_end_ok {rows : Reader} {w at_ e : Std.Usize} {count : Std.U32} (narrow : w.val ≤ 4)
    (room : (file rows).size + 2^35 ≤ Std.Usize.max) (near : at_.val ≤ (file rows).size + 2^34) {stop : Nat} (before : e.val ≤ stop)
    (ran : rows_end rows at_ count w = ok (.Ok e)) :
    at_.val ≤ e.val ∧ SystemLink.Traces.stepsEnd (file rows) w.val stop count.val at_.val = some e.val := by
  unfold rows_end rows_end_loop at ran
  exact steps_ok narrow (by omega) before count.val 0#u32 at_ (by simp) (by omega) ran

#print axioms width_ok
#print axioms rows_end_ok
end TraceSteps
